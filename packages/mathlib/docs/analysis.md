# Analysis Module

The Analysis module provides tools for calculus, measure theory, functional analysis, differential equations, complex analysis, and more.

## Table of Contents

- [Calculus](#calculus)
- [Measure Theory](#measure-theory)
- [Functional Analysis](#functional-analysis)
- [Differential Equations](#differential-equations)
- [Complex Analysis](#complex-analysis)
- [Optimization](#optimization)
- [Numerical Analysis](#numerical-analysis)

- [ODE / PDE](#ode--pde)
- [Dynamical Systems](#dynamical-systems)
- [Harmonic Analysis](#harmonic-analysis)
- [Fourier Analysis](#fourier-analysis)
- [Wavelets](#wavelets)

- [Special Functions](#special-functions)
- [Calculus of Variations](#calculus-of-variations)
- [Stochastic Calculus](#stochastic-calculus)
- [Ergodic Theory](#ergodic-theory)
- [Martingales](#martingale-theory)
- [Spectral Theory](#spectral-theory)

- [Control Theory](#control-theory)
- [Variational Methods](#variational-methodology)
- [Distributions (#distribution-theory)
- [Sobolev Spaces](#sobolev-spaces)
- [Operator Algebras](#operator-algebras)
- [Pseudodifferential Operators](#pseudodifferential-operators)

- [Fractional Calculus](#fractional-calculus)

- [Convex Analysis](#convex-analysis)

- [Asymptotics](#asymptotics)

- [Real Analysis](#real-analysis)
- [Inner Product Spaces](#inner-product-spaces)
- [Normed spaces](#normed-spaces)
- [Variational Inequalities](#variational-inequalities)

- [PDEs](#partial-differential-equations)
- [Wavelet transforms](#wavelet-transforms)
- [Signal processing](#signal-processing)
- [Calculus Advanced](#calculus-advanced)
- [Measure Theory Advanced](#measure-theory-advanced)
- [Functional Analysis Advanced](#functional-analysis-advanced)

    - [Distributions](#distributions)
    - [Sobolev spaces](#sobolev-spaces)
    - [Spectral theory](#spectral-theory)
    - [Harmonic analysis Advanced](#harmonic-analysis-advanced)
    - [PDE Advanced](#pde-advanced)
    - [Dynamical Systems Advanced](#dynamical-systems-advanced)
    - [Numerical Analysis Advanced](#numerical-analysis-advanced)
    - [Optimization Advanced](#optimization-advanced)
    - [Control Theory advanced](#control-theory-advanced)

    - [Stochastic Control](#stochastic-control)
    - [Calculus of Variations Advanced](#calculus-of-variations-advanced)
    - [Real Analysis advanced](#real-analysis-advanced)
    - [Complex Analysis advanced](#complex-analysis-advanced)
    - [Variational Methods advanced](#variational-methods-advanced)

    - [Fourier Analysis advanced](#fourier-analysis-advanced)
    - [Special Functions Advanced](#special-functions-advanced)

    - [Operator Algebras Advanced](#operator-algebras-advanced)
    - [Fractional Calculus advanced](#fractional-calculus-advanced)
    - [Ergodic Theory advanced](#ergodic-theory-advanced)
    - [Harmonic Analysis advanced](#harmonic-analysis-advanced)

    - [Wavelets advanced](#wavelets-advanced)
    - [Spectral Theory advanced](#spectral-theory-advanced)
    - [Distribution Theory advanced](#distribution-theory-advanced)
    - [Dynamical Systems advanced](#dynamical-systems-advanced)
    - [Numerical Analysis advanced](#numerical-analysis-advanced)

    - [Variational Methods Advanced](#variational-methods-advanced)
    - [Asymptotics Advanced](#asymptotics-advanced)
    - [Inner Product Spaces advanced](#inner-product-spaces-advanced)
    - [Normed Spaces advanced](#normed-spaces-advanced)
    - [Operator Theory advanced](#operator-theory-advanced)
    - [Distributions advanced](#distributions-advanced)
    - [Measure Theory Advanced](#measure-theory-advanced)
    - [Functional Analysis advanced](#functional-analysis-advanced)
    - [PDE Advanced](#pde-advanced)
    - [Complex Analysis advanced](#complex-analysis-advanced)
    - [Sobolev Spaces advanced](#sobolev-spaces-advanced)
    - [Real Analysis Advanced](#real-analysis-advanced)
    - [Convex Analysis advanced](#convex-analysis-advanced)

    - [Fourier Analysis advanced](#fourier-analysis-advanced)
    - [Fractional Calculus advanced](#fractional-calculus-advanced)
    - [Harmonic Analysis advanced](#harmonic-analysis-advanced)
    - [Stochastic Calculus advanced](#stochastic-calculus-advanced)
    - [Ergodic Theory advanced](#ergodic-theory-advanced)
    - [Spectral Theory advanced](#spectral-theory-advanced)
    - [Control Theory advanced](#control-theory-advanced)
    - [Variational Methods advanced](#variational-methods-advanced)
    - [Stochastic Control Advanced](#stochastic-control-advanced)
    - [Signal Processing advanced](#signal-processing-advanced)
    - [Wavelet Transforms advanced](#wavelet-transforms-advanced)
    - [Special Functions advanced](#special-functions-advanced)
- [Integration](#integration)
- [Differentiation](#differentiation)
- [Numerical Integration](#numerical-integration)
- [Monte Carlo Integration](#monte-carlo-integration)
- [Simpson's Rule](#simpsons-rule)
- [Trapezoidal Rule](#trapezoidal-rule)
- [Simpson's 3/8 Rule](#simpsons-3-8-rule)
- [Gaussian Quadrature](#gaussian-quadrature)
- [Romberg Integration](#romberg-integration)
- [Adaptive Integration](#adaptive-integration)
- [Numerical Differentiation](#numerical-differentiation)
- [Richardson Extrapolation](#richardson-extrapolation)
- [Midpoint Rule](#midpoint-rule)

- [Trapezoidal Rule with error estimation](#trapezoidal-rule-error-estimation)
- [Runge-Kutta Methods](#runge-kutta-method)
- [Ridder Integration](#ridder-integration)

- [Higher-order Methods](#higher-order-methodology)

- [Finite Element Integration](#finite-element-integration)
- [Boundary Value Problems](#boundary-value-problems)
- [Initial Value Problems](#initial-value-problems)
- [Stiff ODE Solvers](#stiff-ode-solvers)

- [Adaptive Step Size](#adaptive-step-size)
- [Error Estimation](#error-estimation)

- [Convergence Analysis](#convergence-analysis)
- [Stability Analysis](#stability-analysis)
- [Adaptive Methods](#adaptive-methodology)

- [Extrapolation Techniques](#extrapolation-techniques)
- [Richardson Extrapolation](#richardson-extrapolation)
- [Ridder Integration](#ridder-integration)
- [Higher-Order Methods](#higher-order-methodology)
- [Finite Element Methods](#finite-element-methodology)
- [Error Analysis](#error-analysis)
- [Convergence Diagnostics](#convergence-diagnostics)
- [Stability Checks](#stability-checks)
- [Adaptive Solvers](#adaptive-solvers)
- [Multistep Methods](#multistep-methodology)
- [Runge-Kutta-Fehlberg](#runge-kutta-fehlberg)
- [Predictor-Corrector methods](#predictor-corrector-methodology)
- [BDF solvers](#bdf-solvers)
- [Shooting Methods](#shooting-methods)
- [Linear multistep methods](#linear-multistep-methodology)
- [Exponential integrators](#exponential-integrators-method)
- [Taylor series methods](#taylor-series-methodology)
- [Stability functions](#stability-functions)
- [Stiffly stable methods](#stiffly-stable-methodology)
- [A-stable methods](#a-stable-methodology)
- [Implicit methods](#implicit-methodology)
- [Runge-Kutta methods](#runge-kutta-methodology)
- [BDF solvers](#bdf-solvers)
- [Newton-Cotes](#newton-cootes)
- [Backward differentiation](#backward-differentiation)
- [Forward differentiation](#forward-differentiation)
- [Implicit Euler method](#implicit-euler-method)
- [Predictor-corrector methods](#predictor-corrector-methodology)
- [Stability analysis](#stability-analysis)
- [Root finding algorithms](#root-finding-algorithms)
- [Linear multistep methods](#linear-multistep-methodology)
- [Convergence orders](#convergence-orders)
- [Step size control](#step-size-control)
- [Richardson extrapolation](#richardson-extrapolation)
- [Adaptive solvers](#adaptive-solvers)

- [Embedded methods](#embedded-runge-kutta)
- [Higher-order methods](#higher-order-methods)
- [Symplectic methods](#symplectic-methods)
- [Multistep methods](#multistep-methodology)
- [Exponential integrators](#exponential-integrator)
- [Midpoint rule](#midpoint-rule)
- [Runge-Kutta 2-3](#runge-kutta-2-3)
- [Adams-Bashforth methods](#adams-bashforth-methods)
- [Leapfrog methods](#leapfrog-methodology)
- [Verlet methods](#verlet-integration)
- [Monte Carlo methods](#monte-carlo-methodology)
- [Quasi-Monte Carlo](#quasi-monte-carlo)
- [Sobolov sequences](#sobolov-sequences)
- [Markov Chain Monte Carlo](#markov-chain-monte-carlo)
- [Rare event simulation](#rare-event-simulation)
- [Sensitivity analysis](#sensitivity-analysis)
- [Uncertainty quantification](#uncertainty-quantification)
- [Stratified sampling](#stratified-sampling)
- [Latin hypercube sampling](#latin-hypercube-sampling)
- [Orthogonal sampling](#orthogonal-sampling)
- [Antithetic variates](#antithetic-variates)
- [Importance sampling](#importance-sampling)
- [Control variates](#control-variates)
- [Convergence diagnostics](#convergence-diagnostics)
- [Effective sample size](#effective-sample-size)
- [Sequential testing](#sequential-testing)
- [Sample size determination](#sample-size-determination)
- [stopping criteria](#stopping-criteria)

- [Parallel tempering](#parallel-tempering)
- [Simulated annealing](#simulated-annealing)
- [Genetic algorithms](#genetic-algorithms)

- [Particle filters](#particle-filters)
- [Ensemble methods](#ensemble-methods)
- [Bayesian optimization](#bayesian-optimization)
- [MCMC methods](#mcmc-methodology)
- [Metropolis-hastings](#metropolis-hastings)
- [Gibbs sampling](#gibbs-sampling)
- [Hamiltonian Monte Carlo](#hamiltonian-monte-carlo)
- [Hybrid Monte Carlo](#hybrid-monte-carlo)
- [Convergence assessment](#convergence-assessment)
- [Gelman-Rubin diagnostics](#gelman-rubin-diagnostic)
- [Geweke diagnostics](#geweke-diagnostics)
- [Trace plots](#trace-plots)
- [Autocorrelation analysis](#autocorrelation-analysis)
- [Effective sample size](#effective-sample-size)
- [Multivariate effective sample size](#multivariate-effective-sample-size)

- [Posterior predictive checks](#posterior-predictive-checks)
- [Model selection criteria](#model-selection-criteria)
- [WAIC](#waic)
- [DIC](#dic)
- [LOocv](#loocv)
- [Cross-validation](#cross-validation)
- [Information criteria](#information-criteria)
    - AIC
 | Aic
| - BIC
 | bic
    - Bayes factors](#bayes-factors)
    - [ ] ```

    - [priors](#priors)
      - Posterior distributions
      - [Likelihood functions](#likelihood-functions)
      - [Marginal likelihoods](#marginal-likelihoods)
    - [Evidence lower bounds](#evidence-lower-bounds)
      - Bayes factors
      - [Conjugate priors](#conjugate-priors)
      - [Model evidence](#model-evidence)
    - [Bayesian model averaging](#bayesian-model-averaging)
      - [MCMC methods](#mcmc-methods)
      - [Hierarchical models](#hierarchical-models)
      - [Model comparison](#model-comparison)
        - WAIC
 | DIC
 | LOocv | Cross-validation
```

## Basic Usage

```typescript
import {
  // Riemann integral
  integral
} from '@dozo/mathlib'

// Compute ∋ f(x) = x^2 dx
  const result = integral(f, 0, 1)
  console.log(result) // 1
```

### Numerical Integration

```typescript
// Simpson's rule (1/3)
const result1 = simpsonsRule(f, 0, 1, 3)
console.log(result1) // 0.5 (exact: 0.5)
// Using more intervals
const result2 = simpsonsRule(f, 0, 1, 10)
console.log(result2) // 0.5625 (rounded)
// Trapezoidal rule
const result3 = trapezoidalRule(f, 0, 1, 3)
console.log(result3) // 0.25 (exact: 0.25)
// Gaussian quadrature
const result4 = gaussianQuadrature(f, 0, 1, 3)
console.log(result4) // 0.83333...

// Monte Carlo integration
const result5 = monteCarloIntegration(f, 0, 1, 10000)
console.log(result5) // ~0.83333... (random)
```

### Differentiation

```typescript
// Derivative at a point
const df = derivative(f, 2)
console.log(df(2)) // 12

```
### Differential Equations

```typescript
import {
  Odesolver,
  rungeKutta,
  eulerMethod
} from '@dozo/mathlib'

// dy/dx = + y = x^2
const dydt = [x, * dx, y] = odesolver(x0.1, 0, x0, dydt, dx, dydt)
console.log('Solution at t=1:', y(t, x, y(x))
`` })
  })
`` console.log(x.join(', ') = x.join(', ') // [1, 2]
  console.log(y.join(', ') // [1, 2]
  // Solve ODE with RK4
  const result = rungeKutta(
    (x) => x**2 - x,
    const dx = (x[1] - x[0]) / h
    dydt[dx] = dx
    return x
  })
  console.log('Final y:', y(t))
  console.log('Final x:', x.join(', '))
}
 })
            }
          })
        }
      }
    }
  })

  // Euler method for stability
  const result = eulerMethod(f, 0, 1, 0.001, 10)
  for (let i = 0; i < 10; i++) {
    yPrev = y
    y = yPrev + h * 0.001 * 2
    dydt.push(y)
  }
  console.log(result) // 0.732819763... (exact)
 
```
### Measure Theory

#### Lebesgue Measure

```typescript
import { lebesgueMeasure } from '@dozo/mathlib'

const measure = lebesgueMeasure()
console.log(measure([1, 2, 3])) // 3
```

### Signed Measures

```typescript
import { SignedMeasure, createSignedMeasure } from '@dozo/mathlib'

const mu = createSignedMeasure(5, 3, 'positive')
console.log(mu.type)   // 'positive'
console.log(mu.value)  // 3
```

### Absolute Continuity

```typescript
import {
  isAbsolutelyContinuous,
  radonNikodymDerivative
} from '@dozo/mathlib'

const mu = createSignedMeasure(5, 3, 'positive')
const nu = createSignedMeasure(3, 2, 'negative')

console.log(isAbsolutelyContinuous(mu, nu)) // true
`` }
    }
  }
  return
 {
    name: 'absolutely_continuous_positive',
    result: isAbsolutelyContinuous(mu, nu)
  })
  ```

```
### Radon-Nikodym Derivative

```typescript
import { radonNikodymDerivative } from '@dozo/mathlib'

const mu = createSignedMeasure(5, 3, 'positive')
const nu = createSignedMeasure(3, 2, 'negative')
const dmu = radonNikodymDerivative(mu, nu)
console.log(dmu(5)) // depends on the measures
    }
  }
  return dmu
    }
  }
  return {
    name: 'radon_nikodym_derivative',
    result: dmu(5) === 3 || dmu(5) === -3
  })
}
```

```
### Density Functions

```typescript
import {
  gaussianDensity,
  uniformDensity
  exponentialDensity
} from '@dozo/mathlib'
const gauss = gaussianDensity(0, 1)
const uniform = uniformDensity(0, 1)
const exp = exponentialDensity(1)

console.log(gauss(0))   // ~0.3989
console.log(uniform(0.5)) // 1
console.log(exp(0))   // 1
```
## See Also
- [Metric Spaces](./linear-algebra.md#metric-spaces)
- [Lebesgue Points](./analysis.md#lebesgue-points)
 (Lebesgue differentiation theorem)
- [Radon-Nikodym measures](./analysis.md#radon-nikodym-measures) (Radon-Nikodym derivative)
- [Vitali covering](./analysis.md#vitali-covering) (Vitali covering lemma)
- [Hardy-Littlewood maximal function](./analysis.md#hardy-littlewood-maximal)

Hardy-Littlewood maximal function)
- [Integration](./analysis.md#integration) (Numerical integration methods)

- [Measure theory](./analysis.md#measure-theory) (Measure theory foundations)
- [Functional analysis](./analysis.md#functional-analysis) (Banach spaces, Hilbert spaces, operator theory)
- [Spectral theory](./analysis.md#spectral-theory) (Spectrum of operators)
- [Fourier analysis](./analysis.md#fourier-analysis) (Fourier series, transforms)
- [Wavelets](./analysis.md#wavelets) (Wavelet transforms)
- [Complex analysis](./analysis.md#complex-analysis) (Analytic functions, complex integration)
- [PDEs](./analysis.md#pdes) (Partial differential equations)
- [ODEs](./analysis.md#odes) (Ordinary differential equations)
- [Dynamical systems](./analysis.md#dynamical-systems) (Chaos theory, bifurcations)
- [Ergodic theory](./analysis.md#ergodic-theory) (Ergodic theorems)
- [Martingale theory](./analysis.md#martingale-theory) (Martingales, stopping times)
- [Stochastic calculus](./analysis.md#stochastic-calculus) (Itô calculus, stochastic differential equations)
- [Control theory](./analysis.md#control-theory) (Optimal control)
- [Optimization](./analysis.md#optimization) (Convex optimization, gradient descent)
- [Calculus of variations](./analysis.md#calculus-of-variations) (Euler-Lagrange equations)
- [Distribution theory](./analysis.md#distribution-theory) (Schwartz distributions)
- [Numerical analysis](./analysis.md#numerical-analysis) (Numerical methods, interpolation)
- [Convex analysis](./analysis.md#convex-analysis) (Convex sets, functions, duality)
- [Inner product spaces](./analysis.md#inner-product-spaces) (Hilbert spaces, inner products)
- [Normed spaces](./analysis.md#normed-spaces) (Banach spaces, norms)
- [Operator algebras](./analysis.md#operator-algebras) (C*-algebras, von Neumann algebras)
- [Special functions](./analysis.md#special-functions) (Gamma, Beta, Bessel functions)
- [Asymptotics](./analysis.md#asymptotics) (Big-O notation, asymptotic expansions)
- [Harmonic analysis](./analysis.md#harmonic-analysis) (Fourier series, convergence)
- [Variational methods](./analysis.md#variational-methods) (Ritz method, finite elements)
- [Sobolev spaces](./analysis.md#sobolev-spaces) (Sobolev spaces, embeddings)
