import { defineConfig } from 'vitest/config'
import { resolve } from 'path'

export default defineConfig({
  test: {
    globals: true,
    include: ['test/**/*.test.ts', 'packages/mathlib/test/**/*.test.ts'],
    exclude: ['node_modules', 'dist'],
    coverage: {
      provider: 'v8',
      reporter: ['text', 'json', 'html'],
      include: ['packages/*/src/**/*.ts'],
      exclude: ['**/*.d.ts', '**/index.ts']
    }
  },
  resolve: {
    alias: {
      '@dozo/core': resolve(__dirname, 'packages/core/dist/index.js'),
      '@dozo/parser': resolve(__dirname, 'packages/parser/dist/index.js'),
      '@dozo/elaborator': resolve(__dirname, 'packages/elaborator/dist/index.js'),
      '@dozo/tactics': resolve(__dirname, 'packages/tactics/dist/index.js'),
      '@dozo/sdk': resolve(__dirname, 'packages/sdk/dist/index.js'),
    }
  }
})
