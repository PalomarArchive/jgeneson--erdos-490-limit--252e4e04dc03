module

import all Solution
import all Erdos490
import all Erdos490.Basic
import all Erdos490.Blocks
import all Erdos490.BlocksCount
import all Erdos490.BlocksLoss
import all Erdos490.BlocksSieve
import all Erdos490.BlocksUpper
import all Erdos490.CDF
import all Erdos490.CDFCount
import all Erdos490.CDFPoisson
import all Erdos490.CDFTail
import all Erdos490.CDFVariation
import all Erdos490.Comparison
import all Erdos490.Completion
import all Erdos490.Fibers
import all Erdos490.FibersDensity
import all Erdos490.FibersGeometric
import all Erdos490.FibersJump
import all Erdos490.FibersPoisson
import all Erdos490.FibersProfile
import all Erdos490.FibersTail
import all Erdos490.FibersUniform
import all Erdos490.FibersVariation
import all Erdos490.FibersWeights
import all Erdos490.Fourier
import all Erdos490.FourierContinuity
import all Erdos490.FourierDecay
import all Erdos490.FourierDensity
import all Erdos490.FourierDilation
import all Erdos490.FourierPoisson
import all Erdos490.IntervalColors
import all Erdos490.IntervalMeasure
import all Erdos490.IntervalReverse
import all Erdos490.IntervalTransport
import all Erdos490.Large
import all Erdos490.Lower
import all Erdos490.Majority
import all Erdos490.Maximum
import all Erdos490.Passage
import all Erdos490.PrimeCutoff
import all Erdos490.Primes
import all Erdos490.PrimesFinal
import all Erdos490.PrimesLaplace
import all Erdos490.PrimesTauberian
import all Erdos490.PrimesTauberianKernel
import all Erdos490.TargetEstimates
import all Erdos490.TauberianFourier
import all Erdos490.Transfer
import all Erdos490.TransferColors
import all Erdos490.TransferInput
import all Erdos490.TransferProduct
import all Erdos490.TransferShift
import all Erdos490.TransferWindow

#check Erdos490.erdos_490.variants.limit
#print axioms Erdos490.erdos_490.variants.limit

#check Erdos490.positive_limit
#print axioms Erdos490.positive_limit

#check Erdos490.transfers
#print axioms Erdos490.transfers

#check Erdos490.limit_iff
#print axioms Erdos490.limit_iff

#check Erdos490.upper_bound
#print axioms Erdos490.upper_bound

#check Erdos490.eventual_lower
#print axioms Erdos490.eventual_lower

#check Erdos490.separate_large_primes
#print axioms Erdos490.separate_large_primes

#check Erdos490.approximate_by_colors
#print axioms Erdos490.approximate_by_colors

#check Erdos490.colorSize_factor
#print axioms Erdos490.colorSize_factor

#check Erdos490.poisson_at_cutoff
#print axioms Erdos490.poisson_at_cutoff

#check Erdos490.Primes.mertens_limit
#print axioms Erdos490.Primes.mertens_limit

#check Erdos490.Primes.reciprocal_real
#print axioms Erdos490.Primes.reciprocal_real

#check Erdos490.Transport.cutoff
#print axioms Erdos490.Transport.cutoff

#check Erdos490.Transport.assign_intervals
#print axioms Erdos490.Transport.assign_intervals

#check Erdos490.Transport.read_intervals
#print axioms Erdos490.Transport.read_intervals

#check Erdos490.mixed_targets_eventually
#print axioms Erdos490.mixed_targets_eventually

#check Erdos490.occupied_subsequence
#print axioms Erdos490.occupied_subsequence

#check Erdos490.Color.continuity_estimate
#print axioms Erdos490.Color.continuity_estimate

#check Erdos490.Color.completion_bounds
#print axioms Erdos490.Color.completion_bounds

#check Erdos490.Color.q_scale_extra
#print axioms Erdos490.Color.q_scale_extra

#check Erdos490.transfers_of_approx
#print axioms Erdos490.transfers_of_approx

#check Erdos490.convergence_of_transfer
#print axioms Erdos490.convergence_of_transfer

open Lean in
run_cmd do
  let env ← getEnv
  if (env.getModuleIdx? `Challenge).isSome then throwError "proof imports Challenge"
  for file in ← (System.FilePath.mk "Erdos490").readDir do
    if file.path.extension == some "lean" then
      let name := `Erdos490 ++ (file.path.fileStem.getD "").toName
      if (env.getModuleIdx? name).isNone then throwError "missing module {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut count : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if mod.module == `Solution || (`Erdos490).isPrefixOf mod.module then
      unless mod.importAll do
        throwError "missing private declarations for {mod.module}"
      count := count + 1
      for name in data.constNames do
        for ax in ← collectAxioms name do
          unless allowed.contains ax do
            throwError "{name} depends on unexpected dependency {ax}"
        checked := checked + 1
  unless count == 54 && checked != 0 do
    throwError "incomplete audit ({count} modules, {checked} declarations)"
  logInfo m!"Checked {checked} declarations across {count} modules."
