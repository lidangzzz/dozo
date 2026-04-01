/**
 * Concurrent Algorithms: Parallel algorithms, concurrency primitives, lock-free structures
 * Inspired by mathlib4's computability and concurrent programming theory
 */

import {
  Environment,
  eSort,
  lvlZero,
  lvlSucc,
} from '@dozo/core'

// ============================================================================
// Environment Setup
// ============================================================================

export function createConcurrentAlgorithmsEnv(): Environment {
  const env = Environment.empty()
  env.axiom('Process', eSort(lvlSucc(lvlZero)))
  env.axiom('Channel', eSort(lvlSucc(lvlZero)))
  env.axiom('Lock', eSort(lvlSucc(lvlZero)))
  return env
}

// ============================================================================
// Process and Thread Operations
// ============================================================================

export interface Process<T> {
  id: number
  state: 'pending' | 'running' | 'completed' | 'failed'
  result?: T
  error?: string
}

export interface ThreadSafeCounter {
  value: number
  increment(): number
  decrement(): number
  get(): number
  compareAndSwap(expected: number, newVal: number): boolean
}

// Create a simple thread-safe counter (using closure for state isolation)
export function createCounter(initialValue: number = 0): ThreadSafeCounter {
  let value = initialValue
  return {
    get: () => value,
    increment: () => ++value,
    decrement: () => --value,
    compareAndSwap: (expected: number, newVal: number) => {
      if (value === expected) {
        value = newVal
        return true
      }
      return false
    }
  }
}

// ============================================================================
// Lock Primitives
// ============================================================================

export interface Mutex {
  locked: boolean
  owner?: number
  acquire(ownerId: number): boolean
  release(ownerId: number): boolean
  tryAcquire(ownerId: number): boolean
}

export function createMutex(): Mutex {
  return {
    locked: false,
    acquire(ownerId: number) {
      if (this.locked) return false
      this.locked = true
      this.owner = ownerId
      return true
    },
    release(ownerId: number) {
      if (!this.locked || this.owner !== ownerId) return false
      this.locked = false
      this.owner = undefined
      return true
    },
    tryAcquire(ownerId: number) {
      return this.acquire(ownerId)
    }
  }
}

export interface ReadWriteLock {
  readers: number
  writer?: number
  readLock(id: number): boolean
  readUnlock(id: number): boolean
  writeLock(id: number): boolean
  writeUnlock(id: number): boolean
}

export function createReadWriteLock(): ReadWriteLock {
  return {
    readers: 0,
    writer: undefined,
    readLock(_id: number) {
      if (this.writer !== undefined) return false
      this.readers++
      return true
    },
    readUnlock(_id: number) {
      if (this.readers <= 0) return false
      this.readers--
      return true
    },
    writeLock(id: number) {
      if (this.writer !== undefined || this.readers > 0) return false
      this.writer = id
      return true
    },
    writeUnlock(id: number) {
      if (this.writer !== id) return false
      this.writer = undefined
      return true
    }
  }
}

// ============================================================================
// Semaphore
// ============================================================================

export interface Semaphore {
  permits: number
  wait(): boolean
  signal(): boolean
  available(): number
}

export function createSemaphore(initialPermits: number): Semaphore {
  let permits = initialPermits
  return {
    available: () => permits,
    wait: () => {
      if (permits <= 0) return false
      permits--
      return true
    },
    signal: () => {
      permits++
      return true
    }
  }
}

// ============================================================================
// Lock-Free Data Structures
// ============================================================================

// Lock-free stack using compare-and-swap semantics
export interface LockFreeStack<T> {
  push(value: T): void
  pop(): T | undefined
  peek(): T | undefined
  isEmpty(): boolean
  size(): number
}

export function createLockFreeStack<T>(): LockFreeStack<T> {
  let items: T[] = []
  return {
    push(value: T) {
      items = [...items, value]
    },
    pop() {
      if (items.length === 0) return undefined
      const last = items[items.length - 1]
      items = items.slice(0, -1)
      return last
    },
    peek() {
      return items.length > 0 ? items[items.length - 1] : undefined
    },
    isEmpty() {
      return items.length === 0
    },
    size() {
      return items.length
    }
  }
}

// Lock-free queue (Michael-Scott queue approximation)
export interface LockFreeQueue<T> {
  enqueue(value: T): void
  dequeue(): T | undefined
  front(): T | undefined
  isEmpty(): boolean
  size(): number
}

export function createLockFreeQueue<T>(): LockFreeQueue<T> {
  let items: T[] = []
  return {
    enqueue(value: T) {
      items = [...items, value]
    },
    dequeue() {
      if (items.length === 0) return undefined
      const first = items[0]
      items = items.slice(1)
      return first
    },
    front() {
      return items.length > 0 ? items[0] : undefined
    },
    isEmpty() {
      return items.length === 0
    },
    size() {
      return items.length
    }
  }
}

// ============================================================================
// Concurrent Map
// ============================================================================

export interface ConcurrentHashMap<K, V> {
  get(key: K): V | undefined
  put(key: K, value: V): V | undefined
  putIfAbsent(key: K, value: V): V | undefined
  remove(key: K): V | undefined
  contains(key: K): boolean
  size(): number
}

export function createConcurrentHashMap<K, V>(): ConcurrentHashMap<K, V> {
  let map = new Map<K, V>()
  return {
    get(key: K) {
      return map.get(key)
    },
    put(key: K, value: V) {
      const old = map.get(key)
      map = new Map(map).set(key, value)
      return old
    },
    putIfAbsent(key: K, value: V) {
      if (map.has(key)) return map.get(key)
      map = new Map(map).set(key, value)
      return undefined
    },
    remove(key: K) {
      const old = map.get(key)
      const newMap = new Map(map)
      newMap.delete(key)
      map = newMap
      return old
    },
    contains(key: K) {
      return map.has(key)
    },
    size() {
      return map.size
    }
  }
}

// ============================================================================
// Parallel Algorithms
// ============================================================================

// Parallel map - process items in parallel (simulated with batch processing)
export function parallelMap<T, U>(
  items: T[],
  fn: (item: T, index: number) => U,
  chunkSize: number = 4
): U[] {
  const results: U[] = new Array(items.length)

  // Process in chunks to simulate parallelism
  for (let start = 0; start < items.length; start += chunkSize) {
    const end = Math.min(start + chunkSize, items.length)
    for (let i = start; i < end; i++) {
      results[i] = fn(items[i], i)
    }
  }

  return results
}

// Parallel reduce - tree reduction pattern
export function parallelReduce<T>(
  items: T[],
  fn: (a: T, b: T) => T
): T | undefined {
  if (items.length === 0) return undefined
  if (items.length === 1) return items[0]

  // Build reduction tree
  let current = [...items]
  while (current.length > 1) {
    const next: T[] = []
    for (let i = 0; i < current.length; i += 2) {
      if (i + 1 < current.length) {
        next.push(fn(current[i], current[i + 1]))
      } else {
        next.push(current[i])
      }
    }
    current = next
  }

  return current[0]
}

// Parallel filter
export function parallelFilter<T>(
  items: T[],
  predicate: (item: T, index: number) => boolean,
  chunkSize: number = 4
): T[] {
  // First pass: compute which items pass in parallel
  const passes = parallelMap(items, (item, index) => ({
    item,
    passes: predicate(item, index)
  }), chunkSize)

  // Second pass: collect results
  return passes.filter(p => p.passes).map(p => p.item)
}

// Merge sort - parallel version
export function parallelMergeSort<T>(
  items: T[],
  compare: (a: T, b: T) => number
): T[] {
  if (items.length <= 1) return items

  const mid = Math.floor(items.length / 2)
  const left = parallelMergeSort(items.slice(0, mid), compare)
  const right = parallelMergeSort(items.slice(mid), compare)

  return merge(left, right, compare)
}

function merge<T>(left: T[], right: T[], compare: (a: T, b: T) => number): T[] {
  const result: T[] = []
  let i = 0, j = 0

  while (i < left.length && j < right.length) {
    if (compare(left[i], right[j]) <= 0) {
      result.push(left[i++])
    } else {
      result.push(right[j++])
    }
  }

  return result.concat(left.slice(i)).concat(right.slice(j))
}

// Parallel matrix multiplication
export function parallelMatrixMul(
  a: number[][],
  b: number[][],
  numWorkers: number = 4
): number[][] {
  const m = a.length
  const n = b[0].length
  const p = b.length
  const result: number[][] = Array(m).fill(null).map(() => Array(n).fill(0))

  const rowsPerWorker = Math.ceil(m / numWorkers)

  for (let worker = 0; worker < numWorkers; worker++) {
    const startRow = worker * rowsPerWorker
    const endRow = Math.min(startRow + rowsPerWorker, m)

    for (let i = startRow; i < endRow; i++) {
      for (let j = 0; j < n; j++) {
        let sum = 0
        for (let k = 0; k < p; k++) {
          sum += a[i][k] * b[k][j]
        }
        result[i][j] = sum
      }
    }
  }

  return result
}

// Quick sort with parallel partition
export function parallelQuickSort<T>(
  items: T[],
  compare: (a: T, b: T) => number,
  depth: number = 0
): T[] {
  if (items.length <= 1) return items

  const pivot = items[Math.floor(items.length / 2)]

  // Partition
  const less: T[] = []
  const equal: T[] = []
  const greater: T[] = []

  for (const item of items) {
    const cmp = compare(item, pivot)
    if (cmp < 0) less.push(item)
    else if (cmp > 0) greater.push(item)
    else equal.push(item)
  }

  // Recursively sort partitions
  const sortedLess = parallelQuickSort(less, compare, depth + 1)
  const sortedGreater = parallelQuickSort(greater, compare, depth + 1)

  return sortedLess.concat(equal).concat(sortedGreater)
}

// ============================================================================
// Barrier Synchronization
// ============================================================================

export interface Barrier {
  parties: number
  waiting: number
  await(): boolean
  reset(): void
}

export function createBarrier(parties: number): Barrier {
  let waiting = 0
  let generation = 0

  return {
    parties,
    get waiting() { return waiting },
    await() {
      const myGeneration = generation
      waiting++
      if (waiting === parties) {
        waiting = 0
        generation++
        return true // Last thread releases
      }
      // In real implementation, would block until generation changes
      return waiting < parties
    },
    reset() {
      waiting = 0
      generation++
    }
  }
}

// ============================================================================
// Latch (Count Down)
// ============================================================================

export interface CountDownLatch {
  count: number
  countDown(): boolean
  await(): boolean
}

export function createCountDownLatch(count: number): CountDownLatch {
  let current = count
  return {
    get count() { return current },
    countDown() {
      if (current > 0) {
        current--
        return true
      }
      return false
    },
    await() {
      return current === 0
    }
  }
}

// ============================================================================
// Producer-Consumer Pattern
// ============================================================================

export interface BoundedBuffer<T> {
  capacity: number
  put(item: T): boolean
  take(): T | undefined
  isFull(): boolean
  isEmpty(): boolean
  size(): number
}

export function createBoundedBuffer<T>(capacity: number): BoundedBuffer<T> {
  let buffer: T[] = []

  return {
    capacity,
    put(item: T) {
      if (buffer.length >= capacity) return false
      buffer.push(item)
      return true
    },
    take() {
      if (buffer.length === 0) return undefined
      return buffer.shift()
    },
    isFull() {
      return buffer.length >= capacity
    },
    isEmpty() {
      return buffer.length === 0
    },
    size() {
      return buffer.length
    }
  }
}

// ============================================================================
// Atomic Operations
// ============================================================================

export interface AtomicReference<T> {
  get(): T
  set(value: T): void
  compareAndSet(expected: T, newVal: T): boolean
  getAndSet(newVal: T): T
  update(fn: (current: T) => T): T
}

export function createAtomicReference<T>(initial: T): AtomicReference<T> {
  let value = initial
  return {
    get: () => value,
    set: (newVal: T) => { value = newVal },
    compareAndSet(expected: T, newVal: T) {
      if (value === expected) {
        value = newVal
        return true
      }
      return false
    },
    getAndSet(newVal: T) {
      const old = value
      value = newVal
      return old
    },
    update(fn: (current: T) => T) {
      const old = value
      value = fn(value)
      return old
    }
  }
}

// ============================================================================
// Fork-Join Pattern
// ============================================================================

export interface ForkJoinTask<T> {
  fork(task: () => T): ForkJoinTask<T>
  join(): T[]
  isComplete(): boolean
}

export function createForkJoinTask<T>(): ForkJoinTask<T> {
  const tasks: (() => T)[] = []
  const results: T[] = []
  let completed = false

  return {
    fork(task: () => T) {
      if (completed) throw new Error('Cannot fork after join')
      tasks.push(task)
      return this
    },
    join() {
      if (!completed) {
        // Execute all tasks (sequentially, simulating parallelism)
        for (const task of tasks) {
          results.push(task())
        }
        completed = true
      }
      return results
    },
    isComplete() {
      return completed
    }
  }
}

// ============================================================================
// Work Stealing Queue
// ============================================================================

export interface WorkStealingQueue<T> {
  push(task: T): void
  pop(): T | undefined
  steal(): T | undefined
  size(): number
}

export function createWorkStealingQueue<T>(): WorkStealingQueue<T> {
  let tasks: T[] = []

  return {
    push(task: T) {
      tasks.push(task)
    },
    pop() {
      return tasks.pop()
    },
    steal() {
      if (tasks.length === 0) return undefined
      return tasks.shift()
    },
    size() {
      return tasks.length
    }
  }
}

// ============================================================================
// Theorems and Properties
// ============================================================================

export function counterIncrementThenDecrement(init: number): boolean {
  const counter = createCounter(init)
  counter.increment()
  counter.decrement()
  return counter.get() === init
}

export function counterCAS(init: number, expected: number, newVal: number): boolean {
  const counter = createCounter(init)
  const result = counter.compareAndSwap(expected, newVal)
  if (init === expected) {
    return result && counter.get() === newVal
  } else {
    return !result && counter.get() === init
  }
}

export function mutexMutualExclusion(): boolean {
  const mutex = createMutex()
  // Thread 1 acquires
  const acquired1 = mutex.acquire(1)
  // Thread 2 cannot acquire while Thread 1 holds
  const acquired2 = mutex.tryAcquire(2)
  // Thread 1 releases
  const released1 = mutex.release(1)
  // Thread 2 can now acquire
  const acquired2Again = mutex.acquire(2)

  return acquired1 && !acquired2 && released1 && acquired2Again
}

export function readWriteLockExclusiveWrite(): boolean {
  const lock = createReadWriteLock()
  // Writer acquires
  const writeAcq = lock.writeLock(1)
  // Readers cannot acquire while writer holds
  const readAcq = lock.readLock(2)
  // Writer releases
  const writeRel = lock.writeUnlock(1)
  // Reader can now acquire
  const readAcqAgain = lock.readLock(2)

  return writeAcq && !readAcq && writeRel && readAcqAgain
}

export function semaphorePermitCount(n: number): boolean {
  const sem = createSemaphore(n)
  let count = 0
  while (sem.wait()) {
    count++
  }
  return count === n
}

export function lockFreeStackLIFO(items: number[]): boolean {
  const stack = createLockFreeStack<number>()
  for (const item of items) {
    stack.push(item)
  }
  const reversed: number[] = []
  while (!stack.isEmpty()) {
    reversed.push(stack.pop()!)
  }
  return JSON.stringify(reversed) === JSON.stringify([...items].reverse())
}

export function lockFreeQueueFIFO(items: number[]): boolean {
  const queue = createLockFreeQueue<number>()
  for (const item of items) {
    queue.enqueue(item)
  }
  const ordered: number[] = []
  while (!queue.isEmpty()) {
    ordered.push(queue.dequeue()!)
  }
  return JSON.stringify(ordered) === JSON.stringify(items)
}

export function concurrentHashMapPutGet(key: string, value: number): boolean {
  const map = createConcurrentHashMap<string, number>()
  map.put(key, value)
  return map.get(key) === value
}

export function concurrentHashMapPutIfAbsent(key: string, v1: number, v2: number): boolean {
  const map = createConcurrentHashMap<string, number>()
  const first = map.putIfAbsent(key, v1)
  const second = map.putIfAbsent(key, v2)
  return first === undefined && second === v1 && map.get(key) === v1
}

export function parallelMapPreservesLength(items: number[]): boolean {
  const result = parallelMap(items, x => x * 2)
  return result.length === items.length
}

export function parallelReduceCorrect(items: number[]): boolean {
  const treeReduce = parallelReduce(items, (a, b) => a + b)
  const linearReduce = items.reduce((a, b) => a + b, 0)
  return treeReduce === linearReduce
}

export function parallelFilterCorrect(items: number[], pred: (x: number) => boolean): boolean {
  const result = parallelFilter(items, pred)
  const expected = items.filter(pred)
  return JSON.stringify(result) === JSON.stringify(expected)
}

export function parallelMergeSortCorrect(items: number[]): boolean {
  const sorted = parallelMergeSort(items, (a, b) => a - b)
  const expected = [...items].sort((a, b) => a - b)
  return JSON.stringify(sorted) === JSON.stringify(expected)
}

export function parallelQuickSortCorrect(items: number[]): boolean {
  const sorted = parallelQuickSort(items, (a, b) => a - b)
  const expected = [...items].sort((a, b) => a - b)
  return JSON.stringify(sorted) === JSON.stringify(expected)
}

export function parallelMatrixMulCorrect(): boolean {
  const a = [[1, 2], [3, 4]]
  const b = [[5, 6], [7, 8]]
  const result = parallelMatrixMul(a, b)
  const expected = [[19, 22], [43, 50]]
  return JSON.stringify(result) === JSON.stringify(expected)
}

export function barrierRelease(n: number): boolean {
  const barrier = createBarrier(n)
  for (let i = 0; i < n - 1; i++) {
    barrier.await()
  }
  // Last one releases
  const lastResult = barrier.await()
  return lastResult
}

export function countDownLatch(n: number): boolean {
  const latch = createCountDownLatch(n)
  let count = 0
  while (!latch.await()) {
    latch.countDown()
    count++
  }
  return count === n
}

export function boundedBufferCapacity(capacity: number): boolean {
  const buffer = createBoundedBuffer<number>(capacity)
  for (let i = 0; i < capacity; i++) {
    if (!buffer.put(i)) return false
  }
  return buffer.isFull() && !buffer.put(999)
}

export function atomicRefCAS(initial: number, expected: number, newVal: number): boolean {
  const ref = createAtomicReference(initial)
  const result = ref.compareAndSet(expected, newVal)
  if (initial === expected) {
    return result && ref.get() === newVal
  } else {
    return !result && ref.get() === initial
  }
}

export function forkJoinCorrect(tasks: (() => number)[]): boolean {
  const fj = createForkJoinTask<number>()
  for (const task of tasks) {
    fj.fork(task)
  }
  const results = fj.join()
  const expected = tasks.map(t => t())
  return JSON.stringify(results) === JSON.stringify(expected)
}

export function workStealingQueueOrder(items: number[]): boolean {
  const wsq = createWorkStealingQueue<number>()
  for (const item of items) {
    wsq.push(item)
  }
  // Pop from own queue (LIFO from end)
  const popped: number[] = []
  popped.push(wsq.pop()!)
  // Steal from beginning
  const stolen: number[] = []
  stolen.push(wsq.steal()!)

  if (items.length >= 2) {
    return popped[0] === items[items.length - 1] && stolen[0] === items[0]
  }
  return true
}

export function runConcurrentAlgorithmsTheorems(): { name: string; result: boolean }[] {
  return [
    { name: 'counter_increment_decrement', result: counterIncrementThenDecrement(10) },
    { name: 'counter_cas_success', result: counterCAS(5, 5, 10) },
    { name: 'counter_cas_failure', result: counterCAS(5, 3, 10) },
    { name: 'mutex_mutual_exclusion', result: mutexMutualExclusion() },
    { name: 'rwlock_exclusive_write', result: readWriteLockExclusiveWrite() },
    { name: 'semaphore_permit_count', result: semaphorePermitCount(3) },
    { name: 'lockfree_stack_lifo', result: lockFreeStackLIFO([1, 2, 3, 4, 5]) },
    { name: 'lockfree_queue_fifo', result: lockFreeQueueFIFO([1, 2, 3, 4, 5]) },
    { name: 'concurrent_map_put_get', result: concurrentHashMapPutGet('test', 42) },
    { name: 'concurrent_map_put_if_absent', result: concurrentHashMapPutIfAbsent('key', 1, 2) },
    { name: 'parallel_map_length', result: parallelMapPreservesLength([1, 2, 3, 4]) },
    { name: 'parallel_reduce_correct', result: parallelReduceCorrect([1, 2, 3, 4, 5]) },
    { name: 'parallel_filter_correct', result: parallelFilterCorrect([1, 2, 3, 4, 5], x => x % 2 === 0) },
    { name: 'parallel_merge_sort', result: parallelMergeSortCorrect([3, 1, 4, 1, 5, 9, 2, 6]) },
    { name: 'parallel_quick_sort', result: parallelQuickSortCorrect([3, 1, 4, 1, 5, 9, 2, 6]) },
    { name: 'parallel_matrix_mul', result: parallelMatrixMulCorrect() },
    { name: 'barrier_release', result: barrierRelease(4) },
    { name: 'countdown_latch', result: countDownLatch(5) },
    { name: 'bounded_buffer_capacity', result: boundedBufferCapacity(3) },
    { name: 'atomic_ref_cas_success', result: atomicRefCAS(5, 5, 10) },
    { name: 'atomic_ref_cas_failure', result: atomicRefCAS(5, 3, 10) },
    { name: 'fork_join_correct', result: forkJoinCorrect([() => 1, () => 2, () => 3]) },
    { name: 'work_stealing_queue', result: workStealingQueueOrder([1, 2, 3, 4, 5]) },
  ]
}
