module

public import Erdos490.BlocksSieve

/-!
# Counting quotient pairs

For each prime in a block take all pairs of its multiples, one from each
side. The two quotients together recover the prime by admissibility. Their
possible values lie in divisor-closed sets, so the joint bound applies.
-/

@[expose] public section

namespace Erdos490.Blocks

open Finset Real

noncomputable section

variable {U V : Finset ℕ} {x : ℝ} {N K p : ℕ}

/-- The divisors up to a given bound. -/
def divisorsTo (x : ℝ) (U : Finset ℕ) : Finset ℕ :=
  (Ioc 0 ⌊x⌋₊).filter fun d ↦ ∃ u ∈ U, d ∣ u

lemma divisors_bounded (hx : 0 ≤ x) (U : Finset ℕ) : BoundedBy x (divisorsTo x U) := by
  intro d hd
  obtain ⟨h, h'⟩ := mem_Ioc.mp (mem_filter.mp hd).1
  exact ⟨h, (Nat.cast_le.mpr h').trans (Nat.floor_le hx)⟩

lemma divisors_closed (x : ℝ) (U : Finset ℕ) : ClosedUnderDivisors (divisorsTo x U) := by
  intro n hn d hd
  obtain ⟨hn, u, hu, hn'⟩ := mem_filter.mp hn
  obtain ⟨h, h'⟩ := mem_Ioc.mp hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hd h, (Nat.le_of_dvd h hd).trans h'⟩,
    u, hu, dvd_trans hd hn'⟩

lemma divisors_separated (hs : Separated K U V) (x : ℝ) :
    Separated K (divisorsTo x U) (divisorsTo x V) := by
  intro p hp hK a ha b hb hpa hpb
  obtain ⟨_,u,hu,ha'⟩ := mem_filter.mp ha
  obtain ⟨_,v,hv,hb'⟩ := mem_filter.mp hb
  exact hs p hp hK u hu v hv (dvd_trans hpa ha') (dvd_trans hpb hb')

/-- The block of primes to be treated in one step. -/
def block (K : ℕ) := (Ioc K (16*K)).filter Nat.Prime

/-- Current multiples of a prime. -/
def multiples (U : Finset ℕ) (p : ℕ) := U.filter (p ∣ ·)

private lemma quotient_mem (hK : 0 < K) (hu : U ⊆ Icc 1 N) (hp : p ∈ block K)
    {a : ℕ} (ha : a ∈ multiples U p) : a / p ∈ divisorsTo (N / (K : ℝ)) U := by
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  obtain ⟨ha',ha''⟩ := mem_Icc.mp (hu ha)
  have hdiv := Nat.div_dvd_of_dvd hd
  have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).1
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv ha', Nat.le_floor ?_⟩,
    a, ha, hdiv⟩
  rw [le_div_iff₀ (by positivity), ← Nat.cast_mul]
  exact Nat.cast_le.mpr ((Nat.mul_le_mul_left (a/p) hlt.le).trans
    ((Nat.div_mul_cancel hd).le.trans ha''))

private lemma recover (hu : U ⊆ Icc 1 N) (had : Admissible U V)
    {p q a b c d : ℕ} (ha : a ∈ multiples U p) (hb : b ∈ multiples V p)
    (hc : c ∈ multiples U q) (hd : d ∈ multiples V q)
    (he : a / p = c / q) (hf : b / p = d / q) : p = q ∧ a = c ∧ b = d := by
  obtain ⟨ha, hpa⟩ := mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := mem_filter.mp hb
  obtain ⟨hc, hqc⟩ := mem_filter.mp hc
  obtain ⟨hd, hqd⟩ := mem_filter.mp hd
  have heq : a * d = c * b := calc
    _ = (p * (a / p)) * (q * (d / q)) := by rw [Nat.mul_div_cancel' hpa, Nat.mul_div_cancel' hqd]
    _ = (q * (c / q)) * (p * (b / p)) := by rw [he, hf]; ring
    _ = _ := by rw [Nat.mul_div_cancel' hqc, Nat.mul_div_cancel' hpb]
  obtain ⟨hac,hdb⟩ := had a ha d hd c hc b hb heq
  refine ⟨?_,hac,hdb.symm⟩
  have hpos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hpa) (mem_Icc.mp (hu ha)).1
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [Nat.mul_div_cancel' hpa, he, Nat.mul_div_cancel' hqc, hac]

/-- The quotient-pair injection, with no estimates on primes. -/
lemma count_injection (hK : 0 < K) (hu : U ⊆ Icc 1 N) (hv : V ⊆ Icc 1 N)
    (had : Admissible U V) :
    ∑ p ∈ block K, #(multiples U p) * #(multiples V p) ≤
      #(divisorsTo (N / (K : ℝ)) U) * #(divisorsTo (N / (K : ℝ)) V) := by
  let S := (block K).sigma fun p ↦ multiples U p ×ˢ multiples V p
  let f : (Σ _ : ℕ, ℕ × ℕ) → ℕ × ℕ := fun z ↦ (z.2.1 / z.1,z.2.2 / z.1)
  have hinj : Set.InjOn f ↑S := by
    rintro ⟨p,a,b⟩ h ⟨q,c,d⟩ h' he
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_sigma.mp h).2
    obtain ⟨hc,hd⟩ := mem_product.mp (mem_sigma.mp h').2
    obtain ⟨hp,hac,hbd⟩ := recover hu had ha hb hc hd (congrArg Prod.fst he) (congrArg Prod.snd he)
    change p = q at hp
    change a = c at hac
    change b = d at hbd
    rw [hp, hac, hbd]
  rw [← card_product]
  suffices #S ≤ #(divisorsTo (N / (K : ℝ)) U ×ˢ divisorsTo (N / (K : ℝ)) V) by
    simpa only [S, card_sigma, card_product] using this
  refine card_le_card_of_injOn f ?_ hinj
  rintro ⟨p,a,b⟩ h
  obtain ⟨hp,hab⟩ := mem_sigma.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact mem_product.mpr ⟨quotient_mem hK hu hp ha, quotient_mem hK hv hp hb⟩

/-- The total mass of pairs of multiples in the block. -/
lemma count_block (hK : 0 < K) (hKN : K ≤ N) (hu : U ⊆ Icc 1 N) (hv : V ⊆ Icc 1 N)
    (had : Admissible U V) (hs : Separated (16*K) U V) :
    (∑ p ∈ block K, (#(multiples U p) : ℝ) * #(multiples V p)) * log N ≤
      1600 * (N / (K : ℝ))^2 * √K := by
  have hx : 1 ≤ N / (K : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hKN)
  have h := joint_count hK hx (divisors_bounded (by positivity) U)
    (divisors_bounded (by positivity) V) (divisors_closed _ _) (divisors_closed _ _)
    (divisors_separated hs _)
  rw [div_mul_cancel₀ _ (by positivity)] at h
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (log_nonneg ?_)) h
  · exact_mod_cast count_injection hK hu hv had
  · exact_mod_cast hK.trans_le hKN

end

end Erdos490.Blocks
