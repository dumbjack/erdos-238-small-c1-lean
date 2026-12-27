/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 238

*Reference:* [erdosproblems.com/238](https://www.erdosproblems.com/238)
-/

@[expose] public section

open scoped Topology
open Set Filter Real

/--
The prime gap: the difference between the $n+1$-th and $n$-th prime.
-/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace Erdos238

section Helpers

/-- A finite product of distinct primes is squarefree. -/
private lemma squarefree_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha, Nat.squarefree_mul hcop]
    exact ⟨ha_pr.squarefree, ih hs_pr⟩

/-- The `primeFactors` of a finite product of primes `s` is `s`. -/
private lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hprod_ne : ∏ p ∈ s, p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hs_pr p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero hprod_ne,
      ha_pr.primeFactors, ih hs_pr, Finset.singleton_union]

/-- Euler totient of a finite product of distinct primes. -/
private lemma totient_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
      Nat.totient_prime ha_pr, ih hs_pr]

/-- Pointwise inequality for finite products of nonnegative reals. -/
private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs0 (ha0.trans ha_le)

end Helpers

section SelbergSieve

/-- Number of residue classes `x (mod m)` solving `x * (x + d) ≡ 0 (mod m)` for squarefree `m`. -/
private def omegaD (d m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, (if p ∣ d then 1 else 2)

/-- Selberg weight function `g_d(m) = ∏_{p ∣ m} ω_d(p) / (p - ω_d(p))` for squarefree `m`. -/
private noncomputable def gD (d m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (if p ∣ d then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2))

private lemma omegaD_one (d : ℕ) : omegaD d 1 = 1 := by simp [omegaD]

private lemma gD_one (d : ℕ) : gD d 1 = 1 := by simp [gD]

private lemma omegaD_pos (d m : ℕ) : 0 < omegaD d m := by
  unfold omegaD
  exact Finset.prod_pos fun p _ => by split_ifs <;> omega

private lemma omegaD_mul {d m n : ℕ} (hcop : m.Coprime n) :
    omegaD d (m * n) = omegaD d m * omegaD d n := by
  by_cases hm : m = 0
  · subst hm; rw [Nat.coprime_zero_left] at hcop; subst hcop; simp [omegaD]
  by_cases hn : n = 0
  · subst hn; rw [Nat.coprime_zero_right] at hcop; subst hcop; simp [omegaD]
  unfold omegaD
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]

private lemma gD_pos {d m : ℕ} (hd : 2 ∣ d) : 0 < gD d m := by
  unfold gD
  refine Finset.prod_pos fun p hp => ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  split_ifs with hpd
  · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  · have hp_ne2 : p ≠ 2 := fun h => hpd (h ▸ hd)
    have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity

private lemma gD_mul {d m n : ℕ} (hcop : m.Coprime n) :
    gD d (m * n) = gD d m * gD d n := by
  by_cases hm : m = 0
  · subst hm; rw [Nat.coprime_zero_left] at hcop; subst hcop; simp [gD]
  by_cases hn : n = 0
  · subst hn; rw [Nat.coprime_zero_right] at hcop; subst hcop; simp [gD]
  unfold gD
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]

private lemma omegaD_le_divisors_card {d m : ℕ} (hm : Squarefree m) :
    omegaD d m ≤ m.divisors.card := by
  have h1 : omegaD d m ≤ 2 ^ m.primeFactors.card := by
    unfold omegaD
    calc ∏ p ∈ m.primeFactors, (if p ∣ d then 1 else 2)
        ≤ ∏ _p ∈ m.primeFactors, 2 := Finset.prod_le_prod fun p _ => by split_ifs <;> omega
      _ = 2 ^ m.primeFactors.card := by simp
  have h2 : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
    have hpow : m.primeFactors.powerset.card ≤ m.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun s => ∏ p ∈ s, p) ?_ ?_
      · intro s hs
        rw [Finset.mem_coe, Finset.mem_powerset] at hs
        rw [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨?_, hm.ne_zero⟩
        calc ∏ p ∈ s, p ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
          _ ∣ m := Nat.prod_primeFactors_dvd m
      · intro s₁ hs₁ s₂ hs₂ heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
        have h1 := primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs₁ hp))
        have h2 := primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs₂ hp))
        rw [← h1, ← h2, heq]
    simpa [Finset.card_powerset] using hpow
  exact h1.trans h2

private lemma omegaD_lcm_le {d m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    omegaD d (Nat.lcm m₁ m₂) ≤ omegaD d m₁ * omegaD d m₂ := by
  unfold omegaD
  have hlcm0 : Nat.lcm m₁ m₂ ≠ 0 := Nat.lcm_ne_zero hm₁ hm₂
  have hpf : (Nat.lcm m₁ m₂).primeFactors = m₁.primeFactors ∪ m₂.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      rcases (hp.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd (dvd_mul_right m₁ m₂) (dvd_mul_left m₂ m₁)))) with h1 | h2
      · exact Or.inl ⟨hp, h1, hm₁⟩
      · exact Or.inr ⟨hp, h2, hm₂⟩
    · rintro (⟨hp, h1, -⟩ | ⟨hp, h2, -⟩)
      · exact ⟨hp, h1.trans (Nat.dvd_lcm_left m₁ m₂), hlcm0⟩
      · exact ⟨hp, h2.trans (Nat.dvd_lcm_right m₁ m₂), hlcm0⟩
  rw [hpf, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p _ => by split_ifs <;> omega)

/-- For squarefree `m` and even `d`, `∑_{r ∣ m} 1 / g_d(r) = m / ω_d(m)`. -/
private lemma sum_inv_gD_eq {d m : ℕ} (hd : 2 ∣ d) (hm : Squarefree m) :
    ∑ r ∈ m.divisors, (gD d r)⁻¹ = (m : ℝ) / (omegaD d m : ℝ) := by
  have hprod : (m : ℝ) / (omegaD d m : ℝ) =
      ∏ p ∈ m.primeFactors, (1 + (if p ∣ d then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2))⁻¹) := by
    have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
      rw [Nat.cast_prod]
    have hom_eq : (omegaD d m : ℝ) = ∏ p ∈ m.primeFactors, (if p ∣ d then (1 : ℝ) else (2 : ℝ)) := by
      unfold omegaD
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p _ => by split_ifs <;> simp
    rw [hm_eq, hom_eq, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    split_ifs with hpd
    · have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      field_simp; ring
    · have hp_ne2 : p ≠ 2 := fun h => hpd (h ▸ hd)
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      field_simp; ring
  rw [hprod, Finset.prod_one_add]
  refine Finset.sum_nbij (fun r => r.primeFactors) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr) hm.ne_zero
  · intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Nat.mem_divisors] at hr₁ hr₂
    have hsf1 : Squarefree r₁ := hm.squarefree_of_dvd hr₁.1
    have hsf2 : Squarefree r₂ := hm.squarefree_of_dvd hr₂.1
    rw [← Nat.prod_primeFactors_of_squarefree hsf1, ← Nat.prod_primeFactors_of_squarefree hsf2, heq]
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powerset] at hs
    refine ⟨∏ p ∈ s, p, ?_, primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))⟩
    rw [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hm.ne_zero⟩
    calc ∏ p ∈ s, p ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
      _ ∣ m := Nat.prod_primeFactors_dvd m
  · intro r _
    unfold gD
    rw [Finset.prod_inv_distrib]

/-- For squarefree `m` and even `d`, `∑_{u ∣ m} g_d(u) = (m / ω_d(m)) * g_d(m)`. -/
private lemma sum_gD_divisors_eq {d m : ℕ} (hd : 2 ∣ d) (hm : Squarefree m) :
    ∑ u ∈ m.divisors, gD d u = (m : ℝ) / (omegaD d m : ℝ) * gD d m := by
  have h1 : (m : ℝ) / (omegaD d m : ℝ) * gD d m =
      (∑ r ∈ m.divisors, (gD d r)⁻¹) * gD d m := by rw [sum_inv_gD_eq hd hm]
  rw [h1, Finset.sum_mul]
  refine Finset.sum_nbij (fun u => m / u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Nat.mem_divisors] at hu ⊢
    exact ⟨Nat.div_dvd_of_dvd hu.1, hu.2⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Nat.mem_divisors] at hu₁ hu₂
    have h1 := Nat.mul_div_cancel' hu₁.1
    have h2 := Nat.mul_div_cancel' hu₂.1
    have hne : m / u₁ ≠ 0 := by
      intro hz; rw [hz, mul_zero] at h1; exact hu₁.2 h1.symm
    have : u₁ * (m / u₁) = u₂ * (m / u₁) := by rw [h1, heq, h2]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) this
  · intro r hr
    rw [Finset.mem_coe, Nat.mem_divisors] at hr
    refine ⟨m / r, ?_, ?_⟩
    · rw [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd hr.1, hr.2⟩
    · exact Nat.div_div_self hr.1 hr.2
  · intro u hu
    rw [Nat.mem_divisors] at hu
    have hcop : u.Coprime (m / u) := by
      have hm_eq : u * (m / u) = m := Nat.mul_div_cancel' hu.1
      rw [← hm_eq] at hm
      exact (Nat.squarefree_mul_iff.mp hm).1
    have hgm : gD d m = gD d u * gD d (m / u) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hu.1]
      exact gD_mul hcop
    have hpos : gD d (m / u) ≠ 0 := (gD_pos hd).ne'
    rw [hgm]
    field_simp

/-- Number of solutions to `x * (x + d) = 0` in `ZMod m` for squarefree `m`. -/
private lemma card_zmod_sols (d m : ℕ) [NeZero m] (hm : Squarefree m) :
    ((Finset.univ : Finset (ZMod m)).filter (fun x : ZMod m => x * (x + d) = 0)).card =
      omegaD d m := by
  have haux : ∀ (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) [NeZero n] (hn : n = ∏ p ∈ s, p),
      ((Finset.univ : Finset (ZMod n)).filter (fun x : ZMod n => x * (x + d) = 0)).card =
        ∏ p ∈ s, (if p ∣ d then 1 else 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ n _ hn
      simp only [Finset.prod_empty] at hn ⊢
      subst hn
      have hsub : (Finset.univ : Finset (ZMod 1)).filter (fun x : ZMod 1 => x * (x + d) = 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [Subsingleton.elim x 0]
        simp
      rw [hsub]
      simp
    | insert a s ha ih =>
      intro hs n _ hn
      have ha_pr : a.Prime := hs a (Finset.mem_insert_self a s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      set b := ∏ p ∈ s, p with hb_def
      have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs_pr p hp).ne_zero
      have hcop : a.Coprime b :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr (fun h => ha (h ▸ hp))
      have : Fact a.Prime := ⟨ha_pr⟩
      have : NeZero b := ⟨hb_ne⟩
      rw [Finset.prod_insert ha] at hn ⊢
      subst hn
      let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
      have hcard_eq :
          ((Finset.univ : Finset (ZMod (a * b))).filter
            (fun x : ZMod (a * b) => x * (x + d) = 0)).card =
          ((Finset.univ : Finset (ZMod a)).filter (fun x : ZMod a => x * (x + d) = 0)).card *
          ((Finset.univ : Finset (ZMod b)).filter (fun x : ZMod b => x * (x + d) = 0)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
          have he : e (x * (x + d)) = 0 := by rw [hx, map_zero]
          simp only [map_mul, map_add, map_natCast, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at he
          exact he
        · intro x₁ _ x₂ _ h; exact e.injective h
        · intro y hy
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply e.injective
          rw [map_mul, map_add, map_natCast, e.apply_symm_apply, map_zero]
          exact Prod.ext hy.1 hy.2
      rw [hcard_eq, ih hs_pr b hb_def]
      congr 1
      have hset : (Finset.univ : Finset (ZMod a)).filter (fun x : ZMod a => x * (x + d) = 0) =
          {0, -(d : ZMod a)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
      rw [hset]
      by_cases had : a ∣ d
      · have hd0 : (d : ZMod a) = 0 := (ZMod.natCast_eq_zero_iff d a).mpr had
        simp [had, hd0]
      · have hd0 : (d : ZMod a) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d a).mp had
        have hne : (0 : ZMod a) ≠ -(d : ZMod a) := fun h => hd0 (neg_eq_zero.mp h.symm)
        simp [had, Finset.card_pair hne]
  exact haux m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) m
    (Nat.prod_primeFactors_of_squarefree hm).symm

/-- Periodicity count: `|{n ∈ [1, X] : m ∣ n(n+d)} - (ω_d(m)/m) * X| ≤ ω_d(m)` for squarefree `m`. -/
private lemma card_Icc_dvd_mul_add_sub_le (d m X : ℕ) (hm : Squarefree m) :
    |(((Finset.Icc 1 X).filter (fun n => m ∣ n * (n + d))).card : ℝ) -
      (omegaD d m : ℝ) / (m : ℝ) * (X : ℝ)| ≤ (omegaD d m : ℝ) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have : NeZero m := ⟨hm.ne_zero⟩
  let q := X / m
  have hblock : ∀ j : ℕ,
      ((Finset.Icc (j * m + 1) ((j + 1) * m)).filter (fun n => m ∣ n * (n + d))).card =
        omegaD d m := by
    intro j
    rw [← card_zmod_sols d m hm]
    refine Finset.card_bij (fun n _ => (n : ZMod m)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      have := (ZMod.natCast_eq_zero_iff (n * (n + d)) m).mpr hn.2
      simpa using this
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have hmod : n₁ ≡ n₂ [MOD m] := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
      have hjm : (j + 1) * m = j * m + m := by ring
      have h1 : n₁ - (j * m + 1) < m := by omega
      have h2 : n₂ - (j * m + 1) < m := by omega
      have hmod' : (n₁ - (j * m + 1)) % m = (n₂ - (j * m + 1)) % m := by
        have ha : (j * m + 1) + (n₁ - (j * m + 1)) = n₁ := by omega
        have hb : (j * m + 1) + (n₂ - (j * m + 1)) = n₂ := by omega
        exact Nat.ModEq.add_left_cancel' (j * m + 1) (by rw [ha, hb]; exact hmod)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod'
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      let r := (y.val + m - 1) % m
      have hr_lt : r < m := Nat.mod_lt _ hm_pos
      have hcast : ((j * m + 1 + r : ℕ) : ZMod m) = y := by
        have hmod : (j * m + 1 + r) % m = y.val := by
          have hr_eq : (1 + r) % m = y.val % m := by
            dsimp only [r]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : 1 + (y.val + m - 1) = y.val + m := by omega
            rw [this, Nat.add_mod_right]
          rw [add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hr_eq,
            Nat.mod_eq_of_lt y.val_lt]
        rw [← ZMod.natCast_zmod_val y]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          (by change (j * m + 1 + r) % m = y.val % m; rw [hmod, Nat.mod_eq_of_lt y.val_lt])
      refine ⟨j * m + 1 + r, ?_, hcast⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have hmul : (((j * m + 1 + r) * (j * m + 1 + r + d) : ℕ) : ZMod m) =
          ((j * m + 1 + r : ℕ) : ZMod m) * (((j * m + 1 + r : ℕ) : ZMod m) + (d : ZMod m)) := by
        push_cast; ring
      rw [hmul, hcast]
      exact hy
  have hq_count : ((Finset.Icc 1 (q * m)).filter (fun n => m ∣ n * (n + d))).card =
      q * omegaD d m := by
    have hpart : ∀ k : ℕ,
        ((Finset.Icc 1 (k * m)).filter (fun n => m ∣ n * (n + d))).card = k * omegaD d m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hkm : (k + 1) * m = k * m + m := by ring
        have hunion : Finset.Icc 1 ((k + 1) * m) =
            Finset.Icc 1 (k * m) ∪ Finset.Icc (k * m + 1) ((k + 1) * m) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (k * m)) (Finset.Icc (k * m + 1) ((k + 1) * m)) := by
          rw [Finset.disjoint_left]
          intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, hblock k, add_mul, one_mul]
    exact hpart q
  have hlo : q * omegaD d m ≤ ((Finset.Icc 1 X).filter (fun n => m ∣ n * (n + d))).card := by
    rw [← hq_count]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro n hn; rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.div_mul_le_self X m)⟩
  have hhi : ((Finset.Icc 1 X).filter (fun n => m ∣ n * (n + d))).card ≤ (q + 1) * omegaD d m := by
    have hq1 : ((Finset.Icc 1 ((q + 1) * m)).filter (fun n => m ∣ n * (n + d))).card =
        (q + 1) * omegaD d m := by
      have hqm : (q + 1) * m = q * m + m := by ring
      have hunion : Finset.Icc 1 ((q + 1) * m) =
          Finset.Icc 1 (q * m) ∪ Finset.Icc (q * m + 1) ((q + 1) * m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (q * m)) (Finset.Icc (q * m + 1) ((q + 1) * m)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hq_count, hblock q, add_mul, one_mul]
    rw [← hq1]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    intro n hn; rw [Finset.mem_Icc] at hn ⊢
    have hlt : X < (q + 1) * m := by
      dsimp only [q]; linarith [Nat.div_add_mod X m, Nat.mod_lt X hm_pos]
    exact ⟨hn.1, hn.2.trans hlt.le⟩
  have hloR : (q : ℝ) * (omegaD d m : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => m ∣ n * (n + d))).card : ℝ) := by exact_mod_cast hlo
  have hhiR : (((Finset.Icc 1 X).filter (fun n => m ∣ n * (n + d))).card : ℝ) ≤
      ((q : ℝ) + 1) * (omegaD d m : ℝ) := by exact_mod_cast hhi
  have hXlo : (q : ℝ) * (omegaD d m : ℝ) ≤ (omegaD d m : ℝ) / (m : ℝ) * (X : ℝ) := by
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    have hqm : (q : ℝ) * (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X m
    rw [div_mul_eq_mul_div, le_div_iff₀ hmR]
    nlinarith
  have hXhi : (omegaD d m : ℝ) / (m : ℝ) * (X : ℝ) ≤ ((q : ℝ) + 1) * (omegaD d m : ℝ) := by
    have hmR : (0 : ℝ) < (m : ℝ) := by positivity
    have hqm : (X : ℝ) ≤ ((q : ℝ) + 1) * (m : ℝ) := by
      have : X ≤ (q + 1) * m := by
        dsimp only [q]; linarith [Nat.div_add_mod X m, Nat.mod_lt X hm_pos]
      exact_mod_cast this
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- Möbius sign on squarefree numbers: `(-1)^ω(m)`. -/
private def muSf (m : ℕ) : ℝ := (-1 : ℝ) ^ m.primeFactors.card

private lemma muSf_one : muSf 1 = 1 := by simp [muSf]

private lemma muSf_sq (m : ℕ) : muSf m * muSf m = 1 := by
  unfold muSf
  rw [← mul_pow]
  norm_num

private lemma abs_muSf (m : ℕ) : |muSf m| = 1 := by
  unfold muSf
  rw [abs_pow, abs_neg, abs_one, one_pow]

private lemma muSf_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    muSf (m * n) = muSf m * muSf n := by
  unfold muSf
  rw [Nat.primeFactors_mul hm hn, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

/-- Möbius inversion on divisors of a squarefree number: `∑_{u ∣ k} μ(u) = [k = 1]`. -/
private lemma sum_muSf_divisors {k : ℕ} (hk : Squarefree k) :
    ∑ u ∈ k.divisors, muSf u = if k = 1 then 1 else 0 := by
  have hbij : ∑ u ∈ k.divisors, muSf u =
      ∑ s ∈ k.primeFactors.powerset, (-1 : ℝ) ^ s.card := by
    refine Finset.sum_nbij (fun u => u.primeFactors) ?_ ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hu) hk.ne_zero
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Nat.mem_divisors] at hu₁ hu₂
      rw [← Nat.prod_primeFactors_of_squarefree (hk.squarefree_of_dvd hu₁.1),
          ← Nat.prod_primeFactors_of_squarefree (hk.squarefree_of_dvd hu₂.1), heq]
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_powerset] at hs
      refine ⟨∏ p ∈ s, p, ?_, primeFactors_prod_of_primes (fun p hp => Nat.prime_of_mem_primeFactors (hs hp))⟩
      rw [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, hk.ne_zero⟩
      calc ∏ p ∈ s, p ∣ ∏ p ∈ k.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
        _ ∣ k := Nat.prod_primeFactors_dvd k
    · intro u _; rfl
  rw [hbij]
  have hprod : ∑ s ∈ k.primeFactors.powerset, (-1 : ℝ) ^ s.card =
      ∏ _p ∈ k.primeFactors, (1 + (-1 : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [hprod]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · simp only [hk1, ↓reduceIte]
    have hne : k.primeFactors.Nonempty := by
      rw [Nat.nonempty_primeFactors]
      have hk0 : k ≠ 0 := hk.ne_zero
      omega
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by norm_num)

/-- Harmonic sum upper bound: `∑_{k=1}^z 1/k ≤ log z + 1` for `z ≥ 1`. -/
private lemma harmonic_le_log_add_one (z : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) ≤ Real.log (z : ℝ) + 1 := by
  induction z with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hpos : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hmR hm1R
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hmR.ne' hm1R.ne'] at hlog
        have hdiff : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

/-- Harmonic sum lower bound: `log M ≤ ∑_{k=1}^M 1/k` for `M ≥ 1`. -/
private lemma log_le_harmonic (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ k ihk =>
      intro _
      by_cases hk : k = 0
      · subst hk
        simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h ⊢
        exact h
      · have hs : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        have hst : Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hb : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
          rw [Real.log_div hb.ne' ha.ne'] at hlog
          have hdiff : ((k + 1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 =
              1 / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
          linarith
        linarith [ihk (by omega)]
  have hle : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast Nat.le_succ M)
  exact hle.trans (hstrong M hM)

/-- Divisor sum bound: `∑_{m=1}^z τ(m) ≤ z * (log z + 1)` for `z ≥ 1`. -/
private lemma sum_divisors_card_le (z : ℕ) (hz : 1 ≤ z) :
    ∑ m ∈ Finset.Icc 1 z, (m.divisors.card : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := by
  have hswap : ∑ m ∈ Finset.Icc 1 z, m.divisors.card =
      ∑ a ∈ Finset.Icc 1 z, ((Finset.Icc 1 z).filter (a ∣ ·)).card := by
    calc ∑ m ∈ Finset.Icc 1 z, m.divisors.card
        = ∑ m ∈ Finset.Icc 1 z, ∑ a ∈ Finset.Icc 1 z, if a ∣ m then 1 else 0 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [← Finset.card_filter]
          congr 1; ext a
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hdvd, hm0⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hm.2⟩, hdvd⟩
          · rintro ⟨_, hdvd⟩
            exact ⟨hdvd, by omega⟩
      _ = ∑ a ∈ Finset.Icc 1 z, ∑ m ∈ Finset.Icc 1 z, if a ∣ m then 1 else 0 := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 z, ((Finset.Icc 1 z).filter (a ∣ ·)).card := by
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.card_filter]
  have hswapR : ∑ m ∈ Finset.Icc 1 z, (m.divisors.card : ℝ) =
      ∑ a ∈ Finset.Icc 1 z, (((Finset.Icc 1 z).filter (a ∣ ·)).card : ℝ) := by
    exact_mod_cast hswap
  rw [hswapR]
  calc ∑ a ∈ Finset.Icc 1 z, (((Finset.Icc 1 z).filter (a ∣ ·)).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 z, (z : ℝ) / (a : ℝ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.mem_Icc] at ha
        have hcard : ((Finset.Icc 1 z).filter (a ∣ ·)).card ≤ z / a := by
          have hinj : ((Finset.Icc 1 z).filter (a ∣ ·)).card ≤ (Finset.Icc 1 (z / a)).card := by
            refine Finset.card_le_card_of_injOn (fun m => m / a) ?_ ?_
            · intro m hm
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
              exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) (by omega),
                     Nat.div_le_div_right hm.1.2⟩
            · intro m₁ hm₁ m₂ hm₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
              have h1 := Nat.mul_div_cancel' hm₁.2
              have h2 := Nat.mul_div_cancel' hm₂.2
              dsimp only at heq
              rw [← h1, ← h2, heq]
          simpa using hinj
        have hcardR : (((Finset.Icc 1 z).filter (a ∣ ·)).card : ℝ) ≤ ((z / a : ℕ) : ℝ) := by
          exact_mod_cast hcard
        have hdiv : ((z / a : ℕ) : ℝ) ≤ (z : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < a) : (0 : ℝ) < (a : ℝ))]
          exact_mod_cast Nat.div_mul_le_self z a
        exact hcardR.trans hdiv
    _ = (z : ℝ) * ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := by
        gcongr
        exact harmonic_le_log_add_one z hz

/-- Finite geometric series bound for `p ≥ 2`: `∑_{e=0}^M (1/p)^e ≤ p / (p - 1)`. -/
private lemma geom_sum_inv_prime_le (p M : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hne : (1 : ℝ) / (p : ℝ) ≠ 1 := by
    intro h
    have : (1 : ℝ) = (p : ℝ) := by field_simp at h; linarith
    linarith
  rw [geom_sum_eq hne]
  have hneg : (1 : ℝ) / (p : ℝ) - 1 < 0 := by
    have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (M + 1) := by positivity
  have hnum : ((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1 ≥ -1 := by linarith
  have hquot : (((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) ≤
      (-1 : ℝ) / ((1 : ℝ) / (p : ℝ) - 1) := by
    have hpos_neg : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith
    have h1 : (((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
        (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
      have ha : (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) := by ring
      rw [ha, div_neg, ← neg_div, neg_sub]
    have h2 : (-1 : ℝ) / ((1 : ℝ) / (p : ℝ) - 1) = 1 / (1 - (1 : ℝ) / (p : ℝ)) := by
      have ha : (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) := by ring
      rw [ha, div_neg, neg_div, neg_neg]
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) hpos_neg.le
  have hrhs : (-1 : ℝ) / ((1 : ℝ) / (p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp1' : 1 - (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Coprime harmonic sum lower bound: `∑_{a ∈ [1, M], gcd(a, d) = 1} 1/a ≥ (φ(d)/d) * log M`. -/
private lemma sum_inv_coprime_ge (d M : ℕ) (hd : 1 ≤ d) (hM : 1 ≤ M) :
    ((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 M).filter (Nat.Coprime · d), (1 : ℝ) / (a : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd_pos
  -- Step 1: `d / φ(d) = ∏_{p ∈ d.primeFactors} p / (p - 1)`.
  have htot_prod : (d : ℝ) / (Nat.totient d : ℝ) =
      ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have hphi := Nat.totient_eq_mul_prod_factors d
    have hphiR : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hq : (Nat.totient d : ℚ) = (d : ℚ) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) := hphi
      have := congrArg (fun x : ℚ => (x : ℝ)) hq
      push_cast at this
      exact this
    have hne : ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      linarith
    rw [hphiR, div_mul_eq_div_div, div_self (by positivity : (d : ℝ) ≠ 0), one_div,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp
  -- Step 2: `∑_{n=1}^M 1/n ≤ (∑_{a ∈ A} 1/a) * ∏_{p ∈ d.primeFactors} (∑_{e=0}^M (1/p)^e)`.
  let A := (Finset.Icc 1 M).filter (Nat.Coprime · d)
  let B : Finset (d.primeFactors → ℕ) :=
    Fintype.piFinset fun _ : d.primeFactors => Finset.range (M + 1)
  have hprod_sum : ∏ p ∈ d.primeFactors, (∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e) =
      ∑ f ∈ B, ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (f p) := by
    rw [← Finset.prod_coe_sort d.primeFactors]
    exact Finset.prod_univ_sum (t := fun _ : d.primeFactors => Finset.range (M + 1))
      (f := fun (p : d.primeFactors) (e : ℕ) => ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ e)
  have hfac : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) *
        (∑ f ∈ B, ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (f p)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    -- Map each `n ∈ [1, M]` injectively into `A ×ˢ B` preserving `1/n`!
    let phi : ℕ → ℕ × (d.primeFactors → ℕ) := fun n =>
      (n / ∏ p ∈ d.primeFactors, p ^ (n.factorization p), fun p => n.factorization (p : ℕ))
    have hmap : ∀ n ∈ Finset.Icc 1 M,
        phi n ∈ A ×ˢ B ∧
        (1 : ℝ) / (n : ℝ) =
          ((1 : ℝ) / ((phi n).1 : ℝ)) *
            ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((phi n).2 p) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      set b := ∏ p ∈ d.primeFactors, p ^ (n.factorization p) with hb_def
      have hb_dvd : b ∣ n := by
        have hsub : d.primeFactors ∩ n.primeFactors ⊆ n.primeFactors := Finset.inter_subset_right
        have hb_eq : b = ∏ p ∈ d.primeFactors ∩ n.primeFactors, p ^ (n.factorization p) := by
          rw [hb_def]
          symm
          refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
          have h0 : n.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ n.primeFactors :=
              Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hne
            exact hnot (Finset.mem_inter.mpr ⟨hp, hmem⟩)
          simp [h0]
        rw [hb_eq]
        calc ∏ p ∈ d.primeFactors ∩ n.primeFactors, p ^ (n.factorization p)
            ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
              Finset.prod_dvd_prod_of_subset _ _ _ hsub
          _ = n := by
              rw [← Nat.support_factorization n]
              exact Nat.prod_factorization_pow_eq_self hn0
      have hb_pos : 0 < b := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      have ha_mul : (n / b) * b = n := Nat.div_mul_cancel hb_dvd
      have ha_pos : 1 ≤ n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hb_dvd) hb_pos
      have ha_le : n / b ≤ M := (Nat.div_le_self n b).trans hn.2
      have ha_cop : (n / b).Coprime d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hgcd
        obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hgcd
        have hp_a : p ∣ n / b := hp_dvd.trans (Nat.gcd_dvd_left _ _)
        have hp_d : p ∣ d := hp_dvd.trans (Nat.gcd_dvd_right _ _)
        have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_d, hd_pos.ne'⟩
        have hb_fac : b.factorization p = n.factorization p := by
          rw [hb_def, Nat.factorization_prod (fun q hq =>
            (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _).ne')]
          rw [← Finsupp.applyAddHom_apply, map_sum]
          rw [Finset.sum_eq_single p]
          · simp [Finsupp.applyAddHom_apply, hp_pr.factorization]
          · intro q hq hqp
            have hq_pr := Nat.prime_of_mem_primeFactors hq
            simp [Finsupp.applyAddHom_apply, hq_pr.factorization, hqp]
          · intro h; exact absurd hp_mem h
        have ha_ne0 : n / b ≠ 0 := by omega
        have hfac_add := Nat.factorization_mul ha_ne0 hb_pos.ne'
        have hv_eq : n.factorization p = (n / b).factorization p + b.factorization p := by
          conv_lhs => rw [← ha_mul]
          rw [hfac_add, Finsupp.add_apply]
        have hv_pos : 0 < (n / b).factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp_pr ha_ne0 hp_a
        omega
      have hf_mem : (fun p : d.primeFactors => n.factorization (p : ℕ)) ∈ B := by
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        have hp_pr := Nat.prime_of_mem_primeFactors p.2
        have hpow_le : (p : ℕ) ^ (n.factorization (p : ℕ)) ≤ n :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n (p : ℕ))
        have hlt : n.factorization (p : ℕ) < 2 ^ (n.factorization (p : ℕ)) := Nat.lt_two_pow_self
        have h2p : 2 ^ (n.factorization (p : ℕ)) ≤ (p : ℕ) ^ (n.factorization (p : ℕ)) :=
          Nat.pow_le_pow_left hp_pr.two_le _
        omega
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_cop⟩, hf_mem⟩, ?_⟩
      dsimp only [phi]
      have hprod_b : ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (n.factorization (p : ℕ)) =
          (1 : ℝ) / (b : ℝ) := by
        rw [hb_def, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib, ← Finset.prod_coe_sort d.primeFactors]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, one_div, inv_pow]
      rw [hprod_b, ← hb_def]
      have hmulR : ((n / b : ℕ) : ℝ) * (b : ℝ) = (n : ℝ) := by exact_mod_cast ha_mul
      rw [← hmulR]
      have haR : ((n / b : ℕ) : ℝ) ≠ 0 := by positivity
      have hbR : (b : ℝ) ≠ 0 := by positivity
      field_simp
    have hinj : Set.InjOn phi (Finset.Icc 1 M : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
      have h1 : (phi n₁).1 = (phi n₂).1 := congrArg Prod.fst heq
      have h2 : (phi n₁).2 = (phi n₂).2 := congrArg Prod.snd heq
      dsimp only [phi] at h1 h2
      have hb_eq : ∏ p ∈ d.primeFactors, p ^ (n₁.factorization p) =
          ∏ p ∈ d.primeFactors, p ^ (n₂.factorization p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have := congrFun h2 ⟨p, hp⟩
        dsimp only at this
        rw [this]
      have hdvd1 : (∏ p ∈ d.primeFactors, p ^ (n₁.factorization p)) ∣ n₁ := by
        have hsub : d.primeFactors ∩ n₁.primeFactors ⊆ n₁.primeFactors := Finset.inter_subset_right
        have hbe : ∏ p ∈ d.primeFactors, p ^ (n₁.factorization p) =
            ∏ p ∈ d.primeFactors ∩ n₁.primeFactors, p ^ (n₁.factorization p) := by
          symm
          refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
          have h0 : n₁.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ n₁.primeFactors :=
              Nat.support_factorization n₁ ▸ Finsupp.mem_support_iff.mpr hne
            exact hnot (Finset.mem_inter.mpr ⟨hp, hmem⟩)
          simp [h0]
        rw [hbe]
        calc ∏ p ∈ d.primeFactors ∩ n₁.primeFactors, p ^ (n₁.factorization p)
            ∣ ∏ p ∈ n₁.primeFactors, p ^ (n₁.factorization p) :=
              Finset.prod_dvd_prod_of_subset _ _ _ hsub
          _ = n₁ := by
              rw [← Nat.support_factorization n₁]
              exact Nat.prod_factorization_pow_eq_self (by omega)
      have hdvd2 : (∏ p ∈ d.primeFactors, p ^ (n₂.factorization p)) ∣ n₂ := by
        have hsub : d.primeFactors ∩ n₂.primeFactors ⊆ n₂.primeFactors := Finset.inter_subset_right
        have hbe : ∏ p ∈ d.primeFactors, p ^ (n₂.factorization p) =
            ∏ p ∈ d.primeFactors ∩ n₂.primeFactors, p ^ (n₂.factorization p) := by
          symm
          refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
          have h0 : n₂.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ n₂.primeFactors :=
              Nat.support_factorization n₂ ▸ Finsupp.mem_support_iff.mpr hne
            exact hnot (Finset.mem_inter.mpr ⟨hp, hmem⟩)
          simp [h0]
        rw [hbe]
        calc ∏ p ∈ d.primeFactors ∩ n₂.primeFactors, p ^ (n₂.factorization p)
            ∣ ∏ p ∈ n₂.primeFactors, p ^ (n₂.factorization p) :=
              Finset.prod_dvd_prod_of_subset _ _ _ hsub
          _ = n₂ := by
              rw [← Nat.support_factorization n₂]
              exact Nat.prod_factorization_pow_eq_self (by omega)
      rw [← Nat.div_mul_cancel hdvd1, ← Nat.div_mul_cancel hdvd2, h1, hb_eq]
    calc ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 M, ((1 : ℝ) / ((phi n).1 : ℝ)) *
            ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((phi n).2 p) :=
          Finset.sum_congr rfl fun n hn => (hmap n hn).2
      _ = ∑ y ∈ (Finset.Icc 1 M).image phi, ((1 : ℝ) / (y.1 : ℝ)) *
            ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (y.2 p) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ y ∈ A ×ˢ B, ((1 : ℝ) / (y.1 : ℝ)) *
            ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (y.2 p) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro y hy
            rw [Finset.mem_image] at hy
            obtain ⟨n, hn, rfl⟩ := hy
            exact (hmap n hn).1
          · intro y _ _
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ => by positivity)
  have hgeom : ∑ f ∈ B, ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (f p) ≤
      (d : ℝ) / (Nat.totient d : ℝ) := by
    rw [← hprod_sum, htot_prod]
    exact prod_le_prod_nonneg
      (fun p _ => Finset.sum_nonneg fun e _ => by positivity)
      (fun p hp => geom_sum_inv_prime_le p M (Nat.prime_of_mem_primeFactors hp).two_le)
  have hlog : Real.log (M : ℝ) ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ((d : ℝ) / (Nat.totient d : ℝ)) := by
    calc Real.log (M : ℝ)
        ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := log_le_harmonic M hM
      _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) *
            (∑ f ∈ B, ∏ p : d.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (f p)) := hfac
      _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ((d : ℝ) / (Nat.totient d : ℝ)) := by
          gcongr
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hphiR : (0 : ℝ) < (Nat.totient d : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hphiR hdR).le
  have hsimp : ((Nat.totient d : ℝ) / (d : ℝ)) *
      ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ((d : ℝ) / (Nat.totient d : ℝ))) =
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    field_simp
  linarith

/-- Finitary lower bound on the Selberg sum `G = ∑_{u ∈ S_z} g_d(u)`:
`((φ(d)/d) * log M)^2 ≤ ∑_{u ∈ [1, z], sf u} g_d(u)` whenever `M^2 ≤ z`, `2 ∣ d`, `1 ≤ d`, `1 ≤ M`. -/
private lemma G_lower_bound (d z M : ℕ) (hd : 2 ∣ d) (hd1 : 1 ≤ d) (hM : 1 ≤ M) (hMz : M * M ≤ z) :
    (((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2 ≤
      ∑ u ∈ (Finset.Icc 1 z).filter Squarefree, gD d u := by
  let A := (Finset.Icc 1 M).filter (Nat.Coprime · d)
  let Sz := (Finset.Icc 1 z).filter Squarefree
  let Sz_cop := Sz.filter (Nat.Coprime · d)
  -- Step 1: `((φ(d)/d) * log M)^2 ≤ (∑_{a ∈ A} 1/a)^2`.
  have h1 : (((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2 ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hbase := sum_inv_coprime_ge d M hd1 hM
    exact pow_le_pow_left₀ (by positivity) hbase 2
  -- Step 2: `(∑_{a ∈ A} 1/a)^2 ≤ ∑_{u ∈ Sz_cop} g_d(u)`.
  have h2 : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 ≤ ∑ u ∈ Sz_cop, gD d u := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    -- Group pairs `(a, b) ∈ A ×ˢ A` by `rad(a * b) = ∏_{p ∈ (a * b).primeFactors} p`.
    let rad : ℕ × ℕ → ℕ := fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p
    have hrad_mem : ∀ ab ∈ A ×ˢ A, rad ab ∈ Sz_cop := by
      intro ab hab
      rw [Finset.mem_product] at hab
      have ha := Finset.mem_filter.mp hab.1
      have hb := Finset.mem_filter.mp hab.2
      have haI := Finset.mem_Icc.mp ha.1
      have hbI := Finset.mem_Icc.mp hb.1
      have hab_pos : 0 < ab.1 * ab.2 := Nat.mul_pos (by omega) (by omega)
      have hsf : Squarefree (rad ab) :=
        squarefree_prod_of_primes fun p hp => Nat.prime_of_mem_primeFactors hp
      have hle : rad ab ≤ z := by
        calc rad ab ≤ ab.1 * ab.2 := Nat.le_of_dvd hab_pos (Nat.prod_primeFactors_dvd (ab.1 * ab.2))
          _ ≤ M * M := Nat.mul_le_mul haI.2 hbI.2
          _ ≤ z := hMz
      have hpos : 1 ≤ rad ab := Nat.pos_of_ne_zero hsf.ne_zero
      have hcop : (rad ab).Coprime d := by
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ ab.1 * ab.2 := Nat.dvd_of_mem_primeFactors hp
        have hcop_ab : (ab.1 * ab.2).Coprime d := ha.2.mul_left hb.2
        exact hcop_ab.coprime_dvd_left hp_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsf⟩, hcop⟩
    have hgroup : ∑ ab ∈ A ×ˢ A, (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) =
        ∑ u ∈ Sz_cop, ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = u),
          (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    rw [hgroup]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu_cop : u.Coprime d := (Finset.mem_filter.mp hu).2
    have hu_sf : Squarefree u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    -- For fixed `u ∈ Sz_cop`, bound the fiber sum by `gD d u`.
    let E : Finset (ℕ × ℕ) := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).erase (0, 0)
    let F : Finset (u.primeFactors → ℕ × ℕ) := Fintype.piFinset fun _ : u.primeFactors => E
    let psi : ℕ × ℕ → (u.primeFactors → ℕ × ℕ) := fun ab p =>
      (ab.1.factorization (p : ℕ), ab.2.factorization (p : ℕ))
    have hfiber_mem : ∀ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = u),
        psi ab ∈ F ∧
        (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ)) =
          ∏ p : u.primeFactors,
            ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((psi ab p).1 + (psi ab p).2) := by
      intro ab hab
      have hmem := Finset.mem_filter.mp hab
      have hrad_eq : rad ab = u := hmem.2
      have hab_prod := Finset.mem_product.mp hmem.1
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp hab_prod.1).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hab_prod.2).1
      have ha0 : ab.1 ≠ 0 := by omega
      have hb0 : ab.2 ≠ 0 := by omega
      have hpf_eq : (ab.1 * ab.2).primeFactors = u.primeFactors := by
        have := primeFactors_prod_of_primes
          (fun p hp => Nat.prime_of_mem_primeFactors hp : ∀ p ∈ (ab.1 * ab.2).primeFactors, p.Prime)
        dsimp only [rad] at hrad_eq
        rw [← this, hrad_eq]
      have hpsi_F : psi ab ∈ F := by
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_erase, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hp_pr := Nat.prime_of_mem_primeFactors p.2
        have h1_lt : ab.1.factorization (p : ℕ) < M + 1 := by
          have hpow := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd ab.1 (p : ℕ))
          have hlt := Nat.lt_two_pow_self (n := ab.1.factorization (p : ℕ))
          have h2p := Nat.pow_le_pow_left hp_pr.two_le (ab.1.factorization (p : ℕ))
          omega
        have h2_lt : ab.2.factorization (p : ℕ) < M + 1 := by
          have hpow := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd ab.2 (p : ℕ))
          have hlt := Nat.lt_two_pow_self (n := ab.2.factorization (p : ℕ))
          have h2p := Nat.pow_le_pow_left hp_pr.two_le (ab.2.factorization (p : ℕ))
          omega
        have hne00 : (ab.1.factorization (p : ℕ), ab.2.factorization (p : ℕ)) ≠ (0, 0) := by
          intro heq
          have h10 : ab.1.factorization (p : ℕ) = 0 := congrArg Prod.fst heq
          have h20 : ab.2.factorization (p : ℕ) = 0 := congrArg Prod.snd heq
          have hp_mem : (p : ℕ) ∈ (ab.1 * ab.2).primeFactors := by rw [hpf_eq]; exact p.2
          have hp_dvd : (p : ℕ) ∣ ab.1 * ab.2 := Nat.dvd_of_mem_primeFactors hp_mem
          have hpos := Nat.Prime.factorization_pos_of_dvd hp_pr (mul_ne_zero ha0 hb0) hp_dvd
          rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, h10, h20] at hpos
          omega
        exact ⟨hne00, h1_lt, h2_lt⟩
      refine ⟨hpsi_F, ?_⟩
      have hab_eq : ab.1 * ab.2 = ∏ p ∈ u.primeFactors, p ^ ((ab.1 * ab.2).factorization p) := by
        rw [← hpf_eq, ← Nat.support_factorization (ab.1 * ab.2)]
        exact (Nat.prod_factorization_pow_eq_self (mul_ne_zero ha0 hb0)).symm
      have habR : (ab.1 : ℝ) * (ab.2 : ℝ) =
          ∏ p : u.primeFactors, ((p : ℕ) : ℝ) ^ (ab.1.factorization (p : ℕ) + ab.2.factorization (p : ℕ)) := by
        have hnat : ab.1 * ab.2 =
            ∏ p : u.primeFactors, (p : ℕ) ^ (ab.1.factorization (p : ℕ) + ab.2.factorization (p : ℕ)) := by
          rw [hab_eq, ← Finset.prod_coe_sort]
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
        exact_mod_cast hnat
      calc (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ))
          = ((ab.1 : ℝ) * (ab.2 : ℝ))⁻¹ := by ring
        _ = (∏ p : u.primeFactors, ((p : ℕ) : ℝ) ^ (ab.1.factorization (p : ℕ) + ab.2.factorization (p : ℕ)))⁻¹ := by
            rw [habR]
        _ = ∏ p : u.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((psi ab p).1 + (psi ab p).2) := by
            rw [← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun p _ => by rw [one_div, inv_pow]
    have hpsi_inj : Set.InjOn psi (((A ×ˢ A).filter (fun ab => rad ab = u)) : Set (ℕ × ℕ)) := by
      intro ab₁ hab₁ ab₂ hab₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hab₁ hab₂
      have hp1 := Finset.mem_product.mp hab₁.1
      have hp2 := Finset.mem_product.mp hab₂.1
      have ha1_0 : ab₁.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1.1).1).1; omega
      have hb1_0 : ab₁.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1.2).1).1; omega
      have ha2_0 : ab₂.1 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2.1).1).1; omega
      have hb2_0 : ab₂.2 ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2.2).1).1; omega
      have hpf1 : (ab₁.1 * ab₁.2).primeFactors = u.primeFactors := by
        have := primeFactors_prod_of_primes
          (fun p hp => Nat.prime_of_mem_primeFactors hp : ∀ p ∈ (ab₁.1 * ab₁.2).primeFactors, p.Prime)
        dsimp only [rad] at hab₁; rw [← this, hab₁.2]
      have hpf2 : (ab₂.1 * ab₂.2).primeFactors = u.primeFactors := by
        have := primeFactors_prod_of_primes
          (fun p hp => Nat.prime_of_mem_primeFactors hp : ∀ p ∈ (ab₂.1 * ab₂.2).primeFactors, p.Prime)
        dsimp only [rad] at hab₂; rw [← this, hab₂.2]
      have hfac_eq1 : ab₁.1.factorization = ab₂.1.factorization := by
        ext p
        by_cases hpu : p ∈ u.primeFactors
        · exact congrArg Prod.fst (congrFun heq ⟨p, hpu⟩)
        · have h1 : ab₁.1.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ ab₁.1.primeFactors := Nat.support_factorization ab₁.1 ▸ Finsupp.mem_support_iff.mpr hne
            have hsub : ab₁.1.primeFactors ⊆ (ab₁.1 * ab₁.2).primeFactors :=
              Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero ha1_0 hb1_0)
            exact hpu (hpf1 ▸ hsub hmem)
          have h2 : ab₂.1.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ ab₂.1.primeFactors := Nat.support_factorization ab₂.1 ▸ Finsupp.mem_support_iff.mpr hne
            have hsub : ab₂.1.primeFactors ⊆ (ab₂.1 * ab₂.2).primeFactors :=
              Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero ha2_0 hb2_0)
            exact hpu (hpf2 ▸ hsub hmem)
          rw [h1, h2]
      have hfac_eq2 : ab₁.2.factorization = ab₂.2.factorization := by
        ext p
        by_cases hpu : p ∈ u.primeFactors
        · exact congrArg Prod.snd (congrFun heq ⟨p, hpu⟩)
        · have h1 : ab₁.2.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ ab₁.2.primeFactors := Nat.support_factorization ab₁.2 ▸ Finsupp.mem_support_iff.mpr hne
            have hsub : ab₁.2.primeFactors ⊆ (ab₁.1 * ab₁.2).primeFactors :=
              Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero ha1_0 hb1_0)
            exact hpu (hpf1 ▸ hsub hmem)
          have h2 : ab₂.2.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ ab₂.2.primeFactors := Nat.support_factorization ab₂.2 ▸ Finsupp.mem_support_iff.mpr hne
            have hsub : ab₂.2.primeFactors ⊆ (ab₂.1 * ab₂.2).primeFactors :=
              Nat.primeFactors_mono (dvd_mul_left _ _) (mul_ne_zero ha2_0 hb2_0)
            exact hpu (hpf2 ▸ hsub hmem)
          rw [h1, h2]
      exact Prod.ext
        (Nat.factorization_inj ha1_0 ha2_0 hfac_eq1)
        (Nat.factorization_inj hb1_0 hb2_0 hfac_eq2)
    have hprod_F : ∑ f ∈ F, ∏ p : u.primeFactors,
          ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((f p).1 + (f p).2) =
        ∏ p ∈ u.primeFactors, ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2) := by
      rw [← Finset.prod_coe_sort u.primeFactors]
      exact (Finset.prod_univ_sum (t := fun _ : u.primeFactors => E)
        (f := fun (p : u.primeFactors) (e : ℕ × ℕ) => ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ (e.1 + e.2))).symm
    calc ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = u),
            (1 : ℝ) / (ab.1 : ℝ) * ((1 : ℝ) / (ab.2 : ℝ))
        = ∑ ab ∈ (A ×ˢ A).filter (fun ab => rad ab = u),
            ∏ p : u.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((psi ab p).1 + (psi ab p).2) :=
          Finset.sum_congr rfl fun ab hab => (hfiber_mem ab hab).2
      _ = ∑ f ∈ ((A ×ˢ A).filter (fun ab => rad ab = u)).image psi,
            ∏ p : u.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((f p).1 + (f p).2) := by
          rw [Finset.sum_image hpsi_inj]
      _ ≤ ∑ f ∈ F, ∏ p : u.primeFactors, ((1 : ℝ) / ((p : ℕ) : ℝ)) ^ ((f p).1 + (f p).2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro f hf
            rw [Finset.mem_image] at hf
            obtain ⟨ab, hab, rfl⟩ := hf
            exact (hfiber_mem ab hab).1
          · intro f _ _
            exact Finset.prod_nonneg fun p _ => by positivity
      _ = ∏ p ∈ u.primeFactors, ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2) := hprod_F
      _ ≤ gD d u := by
          unfold gD
          refine prod_le_prod_nonneg
            (fun p _ => Finset.sum_nonneg fun e _ => by positivity)
            (fun p hp => ?_)
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_ndvd : ¬ p ∣ d := by
            intro hpd
            have h1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
            rw [hu_cop.gcd_eq_one] at h1
            exact hp_pr.not_dvd_one h1
          simp only [hp_ndvd, ↓reduceIte]
          have hp_ne2 : p ≠ 2 := fun h => hp_ndvd (h ▸ hd)
          have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
          have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have hE_eq : ∑ e ∈ E, ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2) =
              (∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ 2 - 1 := by
            have hmem00 : (0, 0) ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1) := by simp
            have hadd := Finset.add_sum_erase
              (Finset.range (M + 1) ×ˢ Finset.range (M + 1))
              (fun e : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2)) hmem00
            have hfull : ∑ e ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
                ((1 : ℝ) / (p : ℝ)) ^ (e.1 + e.2) =
                (∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ 2 := by
              rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun e _ => by rw [pow_add]
            simp only [add_zero, pow_zero] at hadd
            dsimp only [E]
            linarith
          rw [hE_eq]
          have hgs := geom_sum_inv_prime_le p M hp_pr.two_le
          have hgs_nn : 0 ≤ ∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e :=
            Finset.sum_nonneg fun e _ => by positivity
          have hsq : (∑ e ∈ Finset.range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ 2 ≤
              ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := pow_le_pow_left₀ hgs_nn hgs 2
          have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
            have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            rw [div_pow, sub_le_iff_le_add]
            rw [div_le_iff₀ (by positivity)]
            have hdiff : ((2 : ℝ) / ((p : ℝ) - 2) + 1) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 =
                (p : ℝ) / ((p : ℝ) - 2) := by
              field_simp
              ring
            have hpos : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 2) := by positivity
            linarith
          linarith
  -- Step 3: `∑_{u ∈ Sz_cop} g_d(u) ≤ ∑_{u ∈ Sz} g_d(u)`.
  have h3 : ∑ u ∈ Sz_cop, gD d u ≤ ∑ u ∈ Sz, gD d u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun u _ _ => (gD_pos hd).le)
  exact h1.trans (h2.trans h3)

/-- Selberg upper bound for shifted primes: for even `d ≥ 2`, `z ≥ 1`, `M ≥ 1` with `M^2 ≤ z`,
`|{p ∈ [1, X] : p prime, p + d prime}| ≤ z + X / ((φ(d)/d * log M)^2) + (z * (log z + 1))^2`. -/
private lemma shifted_primes_selberg_core (d X z M : ℕ) (hd : 2 ∣ d) (hd1 : 1 ≤ d)
    (hz : 1 ≤ z) (hM : 2 ≤ M) (hMz : M * M ≤ z) :
    (((Finset.Icc 1 X).filter (fun n => n.Prime ∧ (n + d).Prime)).card : ℝ) ≤
      (z : ℝ) +
      (X : ℝ) / ((((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2) +
      ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 := by
  let Sz := (Finset.Icc 1 z).filter Squarefree
  have h1_mem : 1 ∈ Sz := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  let G : ℝ := ∑ u ∈ Sz, gD d u
  have hG_pos : 0 < G := by
    have hge : gD d 1 ≤ G :=
      Finset.single_le_sum (f := gD d) (fun u _ => (gD_pos hd).le) h1_mem
    rw [gD_one] at hge
    linarith
  -- Define Selberg weights `lam m` for `m ∈ Sz`.
  let hfun : ℕ → ℝ := fun m => (m : ℝ) / (omegaD d m : ℝ)
  let lam : ℕ → ℝ := fun m =>
    hfun m * ∑ r ∈ Sz.filter (m ∣ ·), muSf (r / m) * (muSf r * gD d r / G)
  -- Property 1: `lam 1 = 1`.
  have hlam1 : lam 1 = 1 := by
    dsimp only [lam, hfun]
    rw [omegaD_one, Nat.cast_one, div_one, one_mul]
    have hfilt : Sz.filter (1 ∣ ·) = Sz := by
      ext r; simp
    rw [hfilt]
    have hsum : ∑ r ∈ Sz, muSf (r / 1) * (muSf r * gD d r / G) =
        (∑ r ∈ Sz, gD d r) / G := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.div_one, ← mul_div_assoc, ← mul_assoc, muSf_sq, one_mul]
    rw [hsum, div_self hG_pos.ne']
  -- Property 2: `|lam m| ≤ 1` for `m ∈ Sz`.
  have hlam_abs : ∀ m ∈ Sz, |lam m| ≤ 1 := by
    intro m hm
    have hm_sf : Squarefree m := (Finset.mem_filter.mp hm).2
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hm0 : m ≠ 0 := hm_sf.ne_zero
    have hlam_eq : lam m =
        muSf m / G * (hfun m * gD d m) *
          ∑ q ∈ ((Finset.Icc 1 (z / m)).filter Squarefree).filter (m.Coprime ·), gD d q := by
      dsimp only [lam]
      have hbij : ∑ r ∈ Sz.filter (m ∣ ·), muSf (r / m) * (muSf r * gD d r / G) =
          ∑ q ∈ ((Finset.Icc 1 (z / m)).filter Squarefree).filter (m.Coprime ·),
            muSf m / G * gD d m * gD d q := by
        refine Finset.sum_nbij (fun r => r / m) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_filter] at hr
          have hr_sf : Squarefree r := (Finset.mem_filter.mp hr.1).2
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr.1).1
          have hmul : m * (r / m) = r := Nat.mul_div_cancel' hr.2
          have hsf_split := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr_sf)
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsf_split.2.2⟩, hsf_split.1⟩
          · exact Nat.div_pos (Nat.le_of_dvd (by omega) hr.2) (by omega)
          · exact Nat.div_le_div_right hrI.2
        · intro r₁ hr₁ r₂ hr₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
          rw [← Nat.mul_div_cancel' hr₁.2, ← Nat.mul_div_cancel' hr₂.2, heq]
        · intro q hq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hq
          have hsf_mq : Squarefree (m * q) := Nat.squarefree_mul_iff.mpr ⟨hq.2, hm_sf, hq.1.2⟩
          have hmq_le : m * q ≤ z := by
            calc m * q ≤ m * (z / m) := Nat.mul_le_mul_left m hq.1.1.2
              _ ≤ z := Nat.mul_div_le z m
          have hmq_pos : 1 ≤ m * q := Nat.mul_pos (by omega) (by omega)
          refine ⟨m * q, ?_, Nat.mul_div_cancel_left q (by omega)⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Sz, Finset.mem_Icc]
          exact ⟨⟨⟨hmq_pos, hmq_le⟩, hsf_mq⟩, dvd_mul_right m q⟩
        · intro r hr
          rw [Finset.mem_filter] at hr
          have hr_sf : Squarefree r := (Finset.mem_filter.mp hr.1).2
          have hmul : m * (r / m) = r := Nat.mul_div_cancel' hr.2
          have hsf_split := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr_sf)
          have hq0 : r / m ≠ 0 := hsf_split.2.2.ne_zero
          have hmu_r : muSf r = muSf m * muSf (r / m) := by
            conv_lhs => rw [← hmul]
            exact muSf_mul hm0 hq0 hsf_split.1
          have hg_r : gD d r = gD d m * gD d (r / m) := by
            conv_lhs => rw [← hmul]
            exact gD_mul hsf_split.1
          rw [hmu_r, hg_r]
          have hsq : muSf (r / m) * muSf (r / m) = 1 := muSf_sq (r / m)
          calc muSf (r / m) * (muSf m * muSf (r / m) * (gD d m * gD d (r / m)) / G)
              = (muSf (r / m) * muSf (r / m)) * (muSf m / G * gD d m * gD d (r / m)) := by ring
            _ = muSf m / G * gD d m * gD d (r / m) := by rw [hsq, one_mul]
      rw [hbij, ← Finset.mul_sum]
      ring
    rw [hlam_eq]
    have hsum_div : hfun m * gD d m = ∑ u ∈ m.divisors, gD d u :=
      (sum_gD_divisors_eq hd hm_sf).symm
    rw [hsum_div, abs_mul, abs_mul, abs_div, abs_muSf, abs_of_pos hG_pos]
    let Q := ((Finset.Icc 1 (z / m)).filter Squarefree).filter (m.Coprime ·)
    have hprod_nn1 : 0 ≤ ∑ u ∈ m.divisors, gD d u := Finset.sum_nonneg fun u _ => (gD_pos hd).le
    have hprod_nn2 : 0 ≤ ∑ q ∈ Q, gD d q := Finset.sum_nonneg fun q _ => (gD_pos hd).le
    rw [abs_of_nonneg hprod_nn1, abs_of_nonneg hprod_nn2, mul_assoc, Finset.sum_mul_sum,
      ← Finset.sum_product']
    -- Map `(u, q) ∈ m.divisors ×ˢ Q` injectively into `Sz` via `(u, q) ↦ u * q`.
    have hsub : ∑ uq ∈ m.divisors ×ˢ Q, gD d uq.1 * gD d uq.2 ≤ G := by
      have hinj : Set.InjOn (fun uq : ℕ × ℕ => uq.1 * uq.2) ↑(m.divisors ×ˢ Q) := by
        intro a ha b hb heq
        simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Q, Finset.mem_filter] at ha hb
        dsimp only at heq
        have hgcd_a : Nat.gcd (a.1 * a.2) m = a.1 := by
          have hcop_am : a.2.Coprime m := ha.2.2.symm
          rw [Nat.Coprime.gcd_mul_right_cancel a.1 hcop_am, Nat.gcd_eq_left ha.1.1]
        have hgcd_b : Nat.gcd (b.1 * b.2) m = b.1 := by
          have hcop_bm : b.2.Coprime m := hb.2.2.symm
          rw [Nat.Coprime.gcd_mul_right_cancel b.1 hcop_bm, Nat.gcd_eq_left hb.1.1]
        have h1 : a.1 = b.1 := by rw [← hgcd_a, heq, hgcd_b]
        have ha1_pos : 0 < a.1 := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
        have h2 : a.2 = b.2 := Nat.eq_of_mul_eq_mul_left ha1_pos (h1 ▸ heq)
        exact Prod.ext h1 h2
      have hmaps : ∀ uq ∈ m.divisors ×ˢ Q, uq.1 * uq.2 ∈ Sz ∧ gD d uq.1 * gD d uq.2 = gD d (uq.1 * uq.2) := by
        intro uq huq
        simp only [Finset.mem_product, Nat.mem_divisors, Q, Finset.mem_filter, Finset.mem_Icc] at huq
        have hcop_uq : uq.1.Coprime uq.2 := huq.2.2.coprime_dvd_left huq.1.1
        have hsf_u : Squarefree uq.1 := hm_sf.squarefree_of_dvd huq.1.1
        have hsf_uq : Squarefree (uq.1 * uq.2) := Nat.squarefree_mul_iff.mpr ⟨hcop_uq, hsf_u, huq.2.1.2⟩
        have hu_le : uq.1 ≤ m := Nat.le_of_dvd (by omega) huq.1.1
        have hle : uq.1 * uq.2 ≤ z := by
          calc uq.1 * uq.2 ≤ m * (z / m) := Nat.mul_le_mul hu_le huq.2.1.1.2
            _ ≤ z := Nat.mul_div_le z m
        have hpos : 1 ≤ uq.1 * uq.2 :=
          Nat.mul_pos (Nat.pos_of_dvd_of_pos huq.1.1 (by omega)) (by omega)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsf_uq⟩, (gD_mul hcop_uq).symm⟩
      calc ∑ uq ∈ m.divisors ×ˢ Q, gD d uq.1 * gD d uq.2
          = ∑ uq ∈ m.divisors ×ˢ Q, gD d (uq.1 * uq.2) :=
            Finset.sum_congr rfl fun uq huq => (hmaps uq huq).2
        _ = ∑ v ∈ (m.divisors ×ˢ Q).image (fun uq => uq.1 * uq.2), gD d v := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ v ∈ Sz, gD d v := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => (gD_pos hd).le)
            intro v hv
            rw [Finset.mem_image] at hv
            obtain ⟨uq, huq, rfl⟩ := hv
            exact (hmaps uq huq).1
    rw [one_div, inv_mul_le_iff₀ hG_pos, mul_one]
    exact hsub
  -- Property 3: Diagonalization `∑_{m₁, m₂ ∈ Sz} lam m₁ * lam m₂ * ω(lcm)/lcm = 1 / G`.
  have hdiag : ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz,
      lam m₁ * lam m₂ * ((omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ)) = 1 / G := by
    -- First show `∑_{m ∈ Sz, u ∣ m} lam m / hfun m = muSf u * gD d u / G` for `u ∈ Sz`.
    have hy : ∀ u ∈ Sz, ∑ m ∈ Sz.filter (u ∣ ·), lam m / hfun m = muSf u * gD d u / G := by
      intro u hu
      have hu_sf : Squarefree u := (Finset.mem_filter.mp hu).2
      have hsimp : ∑ m ∈ Sz.filter (u ∣ ·), lam m / hfun m =
          ∑ m ∈ Sz.filter (u ∣ ·), ∑ r ∈ Sz.filter (m ∣ ·), muSf (r / m) * (muSf r * gD d r / G) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm_sf : Squarefree m := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have hpos : hfun m ≠ 0 := by
          dsimp only [hfun]
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_sf.ne_zero
          have homR : (0 : ℝ) < (omegaD d m : ℝ) := by exact_mod_cast omegaD_pos d m
          exact (div_pos hmR homR).ne'
        dsimp only [lam]
        rw [mul_div_cancel_left₀ _ hpos]
      rw [hsimp]
      -- Swap sums over `m` and `r`: `u ∣ m ∣ r`.
      have hswap : ∑ m ∈ Sz.filter (u ∣ ·), ∑ r ∈ Sz.filter (m ∣ ·), muSf (r / m) * (muSf r * gD d r / G) =
          ∑ r ∈ Sz.filter (u ∣ ·),
            (∑ m ∈ Sz.filter (fun m => u ∣ m ∧ m ∣ r), muSf (r / m)) * (muSf r * gD d r / G) := by
        calc ∑ m ∈ Sz.filter (u ∣ ·), ∑ r ∈ Sz.filter (m ∣ ·), muSf (r / m) * (muSf r * gD d r / G)
            = ∑ m ∈ Sz.filter (u ∣ ·), ∑ r ∈ Sz.filter (u ∣ ·),
                if m ∣ r then muSf (r / m) * (muSf r * gD d r / G) else 0 := by
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext r
              simp only [Finset.mem_filter]
              have hum : u ∣ m := (Finset.mem_filter.mp hm).2
              exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hum.trans h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
          _ = ∑ r ∈ Sz.filter (u ∣ ·), ∑ m ∈ Sz.filter (u ∣ ·),
                if m ∣ r then muSf (r / m) * (muSf r * gD d r / G) else 0 := Finset.sum_comm
          _ = ∑ r ∈ Sz.filter (u ∣ ·),
                (∑ m ∈ Sz.filter (fun m => u ∣ m ∧ m ∣ r), muSf (r / m)) * (muSf r * gD d r / G) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext m; simp only [Finset.mem_filter]; tauto
      rw [hswap]
      -- For each `r ∈ Sz` with `u ∣ r`, `∑_{u ∣ m ∣ r} muSf(r / m) = if r = u then 1 else 0`.
      have hinner : ∀ r ∈ Sz.filter (u ∣ ·),
          ∑ m ∈ Sz.filter (fun m => u ∣ m ∧ m ∣ r), muSf (r / m) = if r = u then 1 else 0 := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hr_sf : Squarefree r := (Finset.mem_filter.mp hr.1).2
        have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp hr.1).1
        have hru_sf : Squarefree (r / u) := hr_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hr.2)
        have hbij : ∑ m ∈ Sz.filter (fun m => u ∣ m ∧ m ∣ r), muSf (r / m) =
            ∑ v ∈ (r / u).divisors, muSf v := by
          refine Finset.sum_nbij (fun m => r / m) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_filter] at hm
            rw [Nat.mem_divisors]
            refine ⟨?_, hru_sf.ne_zero⟩
            have h1 : m * (r / m) = r := Nat.mul_div_cancel' hm.2.2
            have h2 : u * (r / u) = r := Nat.mul_div_cancel' hr.2
            obtain ⟨c, hc⟩ := hm.2.1
            have : u * (c * (r / m)) = u * (r / u) := by rw [← mul_assoc, ← hc, h1, h2]
            have hu_pos : 0 < u := Nat.pos_of_ne_zero hu_sf.ne_zero
            exact ⟨c, (Nat.eq_of_mul_eq_mul_left hu_pos this).symm.trans (mul_comm _ _)⟩
          · intro m₁ hm₁ m₂ hm₂ heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
            have h1 := Nat.mul_div_cancel' hm₁.2.2
            have h2 := Nat.mul_div_cancel' hm₂.2.2
            have hq0 : r / m₁ ≠ 0 := by
              intro hz; rw [hz, mul_zero] at h1; exact hr_sf.ne_zero h1.symm
            exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) (by rw [h1, heq, h2])
          · intro v hv
            rw [Finset.mem_coe, Nat.mem_divisors] at hv
            have hv_dvd_r : v ∣ r := hv.1.trans (Nat.div_dvd_of_dvd hr.2)
            refine ⟨r / v, ?_, Nat.div_div_self hv_dvd_r hr_sf.ne_zero⟩
            rw [Finset.mem_coe, Finset.mem_filter]
            have hrv_dvd : r / v ∣ r := Nat.div_dvd_of_dvd hv_dvd_r
            have hrv_sf : Squarefree (r / v) := hr_sf.squarefree_of_dvd hrv_dvd
            have hrv_pos : 1 ≤ r / v := Nat.pos_of_ne_zero hrv_sf.ne_zero
            have hrv_le : r / v ≤ z := (Nat.div_le_self r v).trans hrI.2
            have hu_dvd_rv : u ∣ r / v := by
              obtain ⟨c, hc⟩ := hv.1
              have h1 : u * (v * c) = r := by rw [← hc]; exact Nat.mul_div_cancel' hr.2
              have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos hv.1 (Nat.pos_of_ne_zero hv.2)
              have : v * (u * c) = v * (r / v) := by
                rw [Nat.mul_div_cancel' hv_dvd_r]; linarith
              exact ⟨c, (Nat.eq_of_mul_eq_mul_left hv_pos this).symm⟩
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrv_pos, hrv_le⟩, hrv_sf⟩, hu_dvd_rv, hrv_dvd⟩
          · intro _ _; rfl
        rw [hbij, sum_muSf_divisors hru_sf]
        have hiff : r / u = 1 ↔ r = u := by
          constructor
          · intro h; rw [← Nat.mul_div_cancel' hr.2, h, mul_one]
          · intro h; subst h; exact Nat.div_self (Nat.pos_of_ne_zero hu_sf.ne_zero)
        simp [hiff]
      rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr]]
      rw [Finset.sum_eq_single u]
      · simp
      · intro r _ hru; simp [hru]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hu, dvd_refl u⟩) hnot
    -- Now expand `ω(lcm)/lcm = h(gcd) / (h(m₁) * h(m₂))` and swap sums!
    have hlcm_id : ∀ m₁ ∈ Sz, ∀ m₂ ∈ Sz,
        (omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ) =
          (∑ u ∈ (Nat.gcd m₁ m₂).divisors, (gD d u)⁻¹) / (hfun m₁ * hfun m₂) := by
      intro m₁ hm₁ m₂ hm₂
      have hsf1 : Squarefree m₁ := (Finset.mem_filter.mp hm₁).2
      have hsf2 : Squarefree m₂ := (Finset.mem_filter.mp hm₂).2
      have hgcd_sf : Squarefree (Nat.gcd m₁ m₂) := hsf1.squarefree_of_dvd (Nat.gcd_dvd_left m₁ m₂)
      rw [sum_inv_gD_eq hd hgcd_sf]
      -- `gcd * lcm = m₁ * m₂` and `ω(gcd) * ω(lcm) = ω(m₁) * ω(m₂)`.
      have hgl : Nat.gcd m₁ m₂ * Nat.lcm m₁ m₂ = m₁ * m₂ := Nat.gcd_mul_lcm m₁ m₂
      have hom_gl : omegaD d (Nat.gcd m₁ m₂) * omegaD d (Nat.lcm m₁ m₂) = omegaD d m₁ * omegaD d m₂ := by
        unfold omegaD
        have h1 : (Nat.lcm m₁ m₂).primeFactors = m₁.primeFactors ∪ m₂.primeFactors := by
          ext p; simp only [Nat.mem_primeFactors, Finset.mem_union]
          constructor
          · rintro ⟨hp, hdvd, -⟩
            rcases (hp.dvd_mul.mp (hdvd.trans (Nat.lcm_dvd (dvd_mul_right m₁ m₂) (dvd_mul_left m₂ m₁)))) with ha | hb
            · exact Or.inl ⟨hp, ha, hsf1.ne_zero⟩
            · exact Or.inr ⟨hp, hb, hsf2.ne_zero⟩
          · rintro (⟨hp, ha, -⟩ | ⟨hp, hb, -⟩)
            · exact ⟨hp, ha.trans (Nat.dvd_lcm_left m₁ m₂), Nat.lcm_ne_zero hsf1.ne_zero hsf2.ne_zero⟩
            · exact ⟨hp, hb.trans (Nat.dvd_lcm_right m₁ m₂), Nat.lcm_ne_zero hsf1.ne_zero hsf2.ne_zero⟩
        have h2 : (Nat.gcd m₁ m₂).primeFactors = m₁.primeFactors ∩ m₂.primeFactors := by
          ext p; simp only [Nat.mem_primeFactors, Finset.mem_inter]
          constructor
          · rintro ⟨hp, hdvd, -⟩
            exact ⟨⟨hp, hdvd.trans (Nat.gcd_dvd_left m₁ m₂), hsf1.ne_zero⟩,
                   ⟨hp, hdvd.trans (Nat.gcd_dvd_right m₁ m₂), hsf2.ne_zero⟩⟩
          · rintro ⟨⟨hp, ha, -⟩, ⟨_, hb, -⟩⟩
            exact ⟨hp, Nat.dvd_gcd ha hb, hgcd_sf.ne_zero⟩
        rw [h1, h2, mul_comm, Finset.prod_union_inter]
      have hglR : ((Nat.gcd m₁ m₂ : ℕ) : ℝ) * ((Nat.lcm m₁ m₂ : ℕ) : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) := by
        exact_mod_cast hgl
      have homR : (omegaD d (Nat.gcd m₁ m₂) : ℝ) * (omegaD d (Nat.lcm m₁ m₂) : ℝ) =
          (omegaD d m₁ : ℝ) * (omegaD d m₂ : ℝ) := by exact_mod_cast hom_gl
      dsimp only [hfun]
      have hm1R : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hsf1.ne_zero
      have hm2R : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hsf2.ne_zero
      have hlcmR : ((Nat.lcm m₁ m₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hsf1.ne_zero hsf2.ne_zero
      have hom1R : (omegaD d m₁ : ℝ) ≠ 0 := by exact_mod_cast (omegaD_pos d m₁).ne'
      have hom2R : (omegaD d m₂ : ℝ) ≠ 0 := by exact_mod_cast (omegaD_pos d m₂).ne'
      have homgR : (omegaD d (Nat.gcd m₁ m₂) : ℝ) ≠ 0 := by exact_mod_cast (omegaD_pos d _).ne'
      field_simp
      calc (omegaD d (Nat.lcm m₁ m₂) : ℝ) * (omegaD d (Nat.gcd m₁ m₂) : ℝ) * (m₁ : ℝ) * (m₂ : ℝ)
          = ((omegaD d (Nat.gcd m₁ m₂) : ℝ) * (omegaD d (Nat.lcm m₁ m₂) : ℝ)) * ((m₁ : ℝ) * (m₂ : ℝ)) := by ring
        _ = ((omegaD d m₁ : ℝ) * (omegaD d m₂ : ℝ)) * (((Nat.gcd m₁ m₂ : ℕ) : ℝ) * ((Nat.lcm m₁ m₂ : ℕ) : ℝ)) := by
            rw [homR, ← hglR]
        _ = ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * ((Nat.gcd m₁ m₂ : ℕ) : ℝ) * (omegaD d m₁ : ℝ) * (omegaD d m₂ : ℝ) := by ring
    calc ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz,
            lam m₁ * lam m₂ * ((omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ))
        = ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, ∑ u ∈ Sz,
            if u ∣ m₁ ∧ u ∣ m₂ then (gD d u)⁻¹ * (lam m₁ / hfun m₁) * (lam m₂ / hfun m₂) else 0 := by
          refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
          rw [hlcm_id m₁ hm₁ m₂ hm₂]
          have hsub : (Nat.gcd m₁ m₂).divisors = Sz.filter (fun u => u ∣ m₁ ∧ u ∣ m₂) := by
            ext u
            simp only [Nat.mem_divisors, Finset.mem_filter, Sz, Finset.mem_Icc]
            have hsf1 : Squarefree m₁ := (Finset.mem_filter.mp hm₁).2
            have hm1I := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1
            have hgcd_ne : Nat.gcd m₁ m₂ ≠ 0 := (hsf1.squarefree_of_dvd (Nat.gcd_dvd_left m₁ m₂)).ne_zero
            constructor
            · rintro ⟨hdvd, -⟩
              have hu1 : u ∣ m₁ := hdvd.trans (Nat.gcd_dvd_left m₁ m₂)
              have hu2 : u ∣ m₂ := hdvd.trans (Nat.gcd_dvd_right m₁ m₂)
              have husf : Squarefree u := hsf1.squarefree_of_dvd hu1
              exact ⟨⟨⟨Nat.pos_of_ne_zero husf.ne_zero, (Nat.le_of_dvd (by omega) hu1).trans hm1I.2⟩, husf⟩, hu1, hu2⟩
            · rintro ⟨_, hu1, hu2⟩
              exact ⟨Nat.dvd_gcd hu1 hu2, hgcd_ne⟩
          rw [hsub, ← Finset.sum_filter]
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ u ∈ Sz, (gD d u)⁻¹ * (∑ m₁ ∈ Sz.filter (u ∣ ·), lam m₁ / hfun m₁) *
            (∑ m₂ ∈ Sz.filter (u ∣ ·), lam m₂ / hfun m₂) := by
          trans ∑ u ∈ Sz, ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz,
              if u ∣ m₁ ∧ u ∣ m₂ then (gD d u)⁻¹ * (lam m₁ / hfun m₁) * (lam m₂ / hfun m₂) else 0
          · trans ∑ m₁ ∈ Sz, ∑ u ∈ Sz, ∑ m₂ ∈ Sz,
                if u ∣ m₁ ∧ u ∣ m₂ then (gD d u)⁻¹ * (lam m₁ / hfun m₁) * (lam m₂ / hfun m₂) else 0
            · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
            rw [Finset.sum_filter (s := Sz)]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            by_cases h1 : u ∣ m₁
            · simp only [h1, true_and, ↓reduceIte, Finset.mul_sum]
              rw [Finset.sum_filter (s := Sz)]
              refine Finset.sum_congr rfl fun m₂ _ => by split_ifs <;> ring
            · simp [h1]
      _ = ∑ u ∈ Sz, (gD d u)⁻¹ * (muSf u * gD d u / G) * (muSf u * gD d u / G) := by
          refine Finset.sum_congr rfl fun u hu => by rw [hy u hu]
      _ = (∑ u ∈ Sz, gD d u) / G ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hg0 : gD d u ≠ 0 := (gD_pos hd).ne'
          have hmu2 : muSf u * muSf u = 1 := muSf_sq u
          field_simp
          nlinarith
      _ = 1 / G := by
          change G / G ^ 2 = 1 / G
          field_simp
  -- Step 4: Bound `|{n ∈ [1, X] : n prime, n+d prime}|`.
  let P_all := (Finset.Icc 1 X).filter (fun n => n.Prime ∧ (n + d).Prime)
  let P_lo := P_all.filter (· ≤ z)
  let P_hi := P_all.filter (z < ·)
  have hsplit_card : (P_all.card : ℝ) = (P_lo.card : ℝ) + (P_hi.card : ℝ) := by
    have hunion : P_all = P_lo ∪ P_hi := by
      ext n; simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_filter]
      by_cases h : n ≤ z <;> simp [h]
      omega
    have hdisj : Disjoint P_lo P_hi := by
      rw [Finset.disjoint_left]
      intro n h1 h2; simp only [P_lo, P_hi, Finset.mem_filter] at h1 h2; omega
    have hcard : P_all.card = P_lo.card + P_hi.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hcard
  have hlo_le : (P_lo.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P_lo ⊆ Finset.Icc 1 z := by
      intro n hn
      simp only [P_lo, P_all, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1.1.1, hn.2⟩
    have := Finset.card_le_card hsub
    simpa using (Nat.cast_le (α := ℝ)).mpr this
  have hhi_le : (P_hi.card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 X, (∑ m ∈ Sz.filter (· ∣ n * (n + d)), lam m) ^ 2 := by
    have h1 : (P_hi.card : ℝ) = ∑ n ∈ P_hi, (1 : ℝ) := by simp
    have h2 : ∑ n ∈ P_hi, (1 : ℝ) =
        ∑ n ∈ P_hi, (∑ m ∈ Sz.filter (· ∣ n * (n + d)), lam m) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [P_hi, P_all, Finset.mem_filter, Finset.mem_Icc] at hn
      have hfilt : Sz.filter (· ∣ n * (n + d)) = {1} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hmSz, hdvd⟩
          by_contra hm1
          have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hmSz).1
          obtain ⟨p, hp_pr, hp_m⟩ := Nat.exists_prime_and_dvd hm1
          have hp_le_z : p ≤ z := (Nat.le_of_dvd (by omega) hp_m).trans hmI.2
          have hp_dvd_prod : p ∣ n * (n + d) := hp_m.trans hdvd
          rcases hp_pr.dvd_mul.mp hp_dvd_prod with hpn | hpnd
          · have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hn.1.2.1).mp hpn
            omega
          · have hpeq : p = n + d := (Nat.prime_dvd_prime_iff_eq hp_pr hn.1.2.2).mp hpnd
            omega
        · rintro rfl
          exact ⟨h1_mem, one_dvd _⟩
      rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
    rw [h1, h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro n hn
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  -- Expand the Selberg square sum.
  have hexpand : ∑ n ∈ Finset.Icc 1 X, (∑ m ∈ Sz.filter (· ∣ n * (n + d)), lam m) ^ 2 =
      ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, lam m₁ * lam m₂ *
        (((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 X, (∑ m ∈ Sz.filter (· ∣ n * (n + d)), lam m) ^ 2
        = ∑ n ∈ Finset.Icc 1 X, ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz,
            if Nat.lcm m₁ m₂ ∣ n * (n + d) then lam m₁ * lam m₂ else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          by_cases h1 : m₁ ∣ n * (n + d)
          · simp only [h1, ↓reduceIte, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            have hiff : Nat.lcm m₁ m₂ ∣ n * (n + d) ↔ m₂ ∣ n * (n + d) := by
              rw [Nat.lcm_dvd_iff]; tauto
            simp [hiff]
          · simp only [h1, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun m₂ _ => ?_
            have hnot : ¬ Nat.lcm m₁ m₂ ∣ n * (n + d) := fun h => h1 ((Nat.dvd_lcm_left m₁ m₂).trans h)
            simp [hnot]
      _ = ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, ∑ n ∈ Finset.Icc 1 X,
            if Nat.lcm m₁ m₂ ∣ n * (n + d) then lam m₁ * lam m₂ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
      _ = ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, lam m₁ * lam m₂ *
            (((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) := by
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split into main term (`X / G`) and error term (`≤ (z * (log z + 1))^2`).
  have hmain_err : ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, lam m₁ * lam m₂ *
        (((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) ≤
      (X : ℝ) / G + ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 := by
    have hsplit : ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, lam m₁ * lam m₂ *
          (((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) =
        (X : ℝ) * (∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz,
          lam m₁ * lam m₂ * ((omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ))) +
        ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, lam m₁ * lam m₂ *
          ((((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) -
            (omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * (X : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₂ _ => by ring
    rw [hsplit, hdiag]
    have hXdiv : (X : ℝ) * (1 / G) = (X : ℝ) / G := by ring
    rw [hXdiv]
    gcongr
    calc ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, lam m₁ * lam m₂ *
            ((((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) -
              (omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * (X : ℝ))
        ≤ ∑ m₁ ∈ Sz, ∑ m₂ ∈ Sz, (omegaD d m₁ : ℝ) * (omegaD d m₂ : ℝ) := by
          refine Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => ?_
          have hsf1 : Squarefree m₁ := (Finset.mem_filter.mp hm₁).2
          have hsf2 : Squarefree m₂ := (Finset.mem_filter.mp hm₂).2
          have hlcm_sf : Squarefree (Nat.lcm m₁ m₂) := by
            rw [Nat.squarefree_iff_prime_squarefree]
            intro p hp hdvd
            have h12 : ¬ (p * p ∣ m₁) ∧ ¬ (p * p ∣ m₂) :=
              ⟨Nat.squarefree_iff_prime_squarefree.mp hsf1 p hp,
               Nat.squarefree_iff_prime_squarefree.mp hsf2 p hp⟩
            have hfac := Nat.factorization_lcm hsf1.ne_zero hsf2.ne_zero
            have hv : 2 ≤ (Nat.lcm m₁ m₂).factorization p := by
              have hpp : p ^ 2 ∣ Nat.lcm m₁ m₂ := by rwa [sq]
              exact (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hsf1.ne_zero hsf2.ne_zero)).mp hpp
            rw [hfac, Finsupp.sup_apply] at hv
            rcases le_max_iff.mp hv with hv1 | hv2
            · exact h12.1 (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hsf1.ne_zero).mpr hv1)
            · exact h12.2 (by rw [← sq]; exact (hp.pow_dvd_iff_le_factorization hsf2.ne_zero).mpr hv2)
          have herr := card_Icc_dvd_mul_add_sub_le d (Nat.lcm m₁ m₂) X hlcm_sf
          have hl1 : |lam m₁| ≤ 1 := hlam_abs m₁ hm₁
          have hl2 : |lam m₂| ≤ 1 := hlam_abs m₂ hm₂
          have hom_le : (omegaD d (Nat.lcm m₁ m₂) : ℝ) ≤ (omegaD d m₁ : ℝ) * (omegaD d m₂ : ℝ) := by
            exact_mod_cast omegaD_lcm_le hsf1.ne_zero hsf2.ne_zero
          calc lam m₁ * lam m₂ *
                  ((((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) -
                    (omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * (X : ℝ))
              ≤ |lam m₁ * lam m₂ *
                  ((((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) -
                    (omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * (X : ℝ))| := le_abs_self _
            _ = |lam m₁| * |lam m₂| *
                  |(((Finset.Icc 1 X).filter (fun n => Nat.lcm m₁ m₂ ∣ n * (n + d))).card : ℝ) -
                    (omegaD d (Nat.lcm m₁ m₂) : ℝ) / ((Nat.lcm m₁ m₂ : ℕ) : ℝ) * (X : ℝ)| := by
                rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 * (omegaD d (Nat.lcm m₁ m₂) : ℝ) := by
                have h12 : |lam m₁| * |lam m₂| ≤ 1 * 1 :=
                  mul_le_mul hl1 hl2 (abs_nonneg _) zero_le_one
                exact mul_le_mul h12 herr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
            _ ≤ (omegaD d m₁ : ℝ) * (omegaD d m₂ : ℝ) := by linarith
      _ = (∑ m ∈ Sz, (omegaD d m : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
      _ ≤ ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 := by
          have hsum_le : ∑ m ∈ Sz, (omegaD d m : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := by
            calc ∑ m ∈ Sz, (omegaD d m : ℝ)
                ≤ ∑ m ∈ Sz, (m.divisors.card : ℝ) := by
                  refine Finset.sum_le_sum fun m hm => ?_
                  exact_mod_cast omegaD_le_divisors_card (Finset.mem_filter.mp hm).2
              _ ≤ ∑ m ∈ Finset.Icc 1 z, (m.divisors.card : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => Nat.cast_nonneg _)
              _ ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := sum_divisors_card_le z hz
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum_le 2
  -- Step 5: Substitute `G_lower_bound`.
  have hG_lb := G_lower_bound d z M hd hd1 (by omega) hMz
  have hlb_pos : 0 < (((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2 := by
    have hphi_pos : 0 < Nat.totient d := Nat.totient_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    positivity
  have hX_div_le : (X : ℝ) / G ≤ (X : ℝ) / ((((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg X) hlb_pos hG_lb
  linarith [hhi_le, hexpand, hmain_err]

/-- Quantitative Selberg upper bound for shifted primes: for `X ≥ 2^16 = 65536` and even `d ≥ 2`,
`|{p ∈ [1, X] : p prime, p + d prime}| ≤ 40000 * (d / φ(d))^2 * X / (log X)^2`. -/
private lemma shifted_primes_selberg_bound (d X : ℕ) (hd : 2 ∣ d) (hd1 : 1 ≤ d) (hX : 65536 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n => n.Prime ∧ (n + d).Prime)).card : ℝ) ≤
      40000 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge : (65536 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set x18 : ℝ := (X : ℝ) ^ (1 / 8 : ℝ)
  set x116 : ℝ := (X : ℝ) ^ (1 / 16 : ℝ)
  have hx116_ge2 : (2 : ℝ) ≤ x116 := by
    have h2 : (2 : ℝ) ^ (16 : ℕ) ≤ (X : ℝ) := by norm_num; linarith
    calc (2 : ℝ) = ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hx18_eq : x18 = x116 * x116 := by
    dsimp only [x18, x116]
    rw [← Real.rpow_add hX_pos]
    norm_num
  have hx18_ge4 : (4 : ℝ) ≤ x18 := by nlinarith
  set M : ℕ := ⌊x18⌋₊
  set z : ℕ := M * M
  have hM_ge4 : 4 ≤ M := Nat.le_floor (by exact_mod_cast hx18_ge4)
  have hM_ge2 : 2 ≤ M := by omega
  have hz_ge1 : 1 ≤ z := by dsimp only [z]; nlinarith
  have hM_le_x18 : (M : ℝ) ≤ x18 := Nat.floor_le (by positivity)
  have hM_ge_x116 : x116 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one x18
    nlinarith
  have hz_le_x14 : (z : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (z : ℝ) = (M : ℝ) * (M : ℝ) := by dsimp only [z]; push_cast; ring
    have h2 : x18 * x18 = (X : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [x18]; rw [← Real.rpow_add hX_pos]; norm_num
    nlinarith [hM_le_x18, Nat.cast_nonneg (α := ℝ) M]
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have he : Real.exp 1 < 65536 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [Real.le_log_iff_exp_le hX_pos]
    linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  -- Bound 1: `log M ≥ (1 / 16) * log X`.
  have hlogM_ge : (1 / 16 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
    calc (1 / 16 : ℝ) * Real.log (X : ℝ)
        = Real.log x116 := by dsimp only [x116]; rw [Real.log_rpow hX_pos]
      _ ≤ Real.log (M : ℝ) := Real.log_le_log (by linarith) hM_ge_x116
  -- Bound 2: `log X ≤ 8 * X^(1/8)`.
  have hlogX_le : Real.log (X : ℝ) ≤ 8 * x18 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x18)
    have h1 : Real.log x18 = (1 / 8 : ℝ) * Real.log (X : ℝ) := by
      dsimp only [x18]; rw [Real.log_rpow hX_pos]
    linarith
  -- Bound 3: `(z * (log z + 1))^2 ≤ 16384 * X / (log X)^2`.
  have hz_le_X : (z : ℝ) ≤ (X : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le_X
  have herr_le : ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 ≤
      16384 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (z : ℝ) * (Real.log (z : ℝ) + 1) ≤ (X : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.log (X : ℝ)) := by
      have hlogz_nn : 0 ≤ Real.log (z : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hz_ge1 : (1 : ℝ) ≤ (z : ℝ)); linarith
      exact mul_le_mul hz_le_x14 (by linarith) hlogz_nn (by positivity)
    have hsq1 : ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 ≤
        ((X : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.log (X : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hz_ge1 : (1 : ℝ) ≤ (z : ℝ)); positivity) h1 2
    have hsq2 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hpow4 : (Real.log (X : ℝ)) ^ 4 ≤ (8 * x18) ^ 4 :=
      pow_le_pow_left₀ hlogX_pos.le hlogX_le 4
    have hx18_4 : x18 ^ 4 = (X : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [x18]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hx12_sq : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    calc ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 * (Real.log (X : ℝ)) ^ 2
        ≤ ((X : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.log (X : ℝ))) ^ 2 * (Real.log (X : ℝ)) ^ 2 := by gcongr
      _ = 4 * ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by ring
      _ = 4 * (X : ℝ) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ 4 := by rw [hsq2]
      _ ≤ 4 * (X : ℝ) ^ (1 / 2 : ℝ) * (8 * x18) ^ 4 := by gcongr
      _ = 16384 * ((X : ℝ) ^ (1 / 2 : ℝ) * x18 ^ 4) := by ring
      _ = 16384 * (X : ℝ) := by rw [hx18_4, hx12_sq]
  -- Bound 4: `z ≤ (z * (log z + 1))^2`.
  have hz_le_err : (z : ℝ) ≤ ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge1
    have h2 : (1 : ℝ) ≤ Real.log (z : ℝ) + 1 := by
      have := Real.log_nonneg h1; linarith
    have h3 : (z : ℝ) ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) := by nlinarith
    nlinarith
  -- Bound 5: Main term `X / ((φ(d)/d * log M)^2) ≤ 256 * (d/φ(d))^2 * X / (log X)^2`.
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hmain_le : (X : ℝ) / ((((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2) ≤
      256 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hden : (((Nat.totient d : ℝ) / (d : ℝ)) * ((1 / 16 : ℝ) * Real.log (X : ℝ))) ^ 2 ≤
        (((Nat.totient d : ℝ) / (d : ℝ)) * Real.log (M : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) (by gcongr) 2
    have h1 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hden
    have h2 : (X : ℝ) / ((((Nat.totient d : ℝ) / (d : ℝ)) * ((1 / 16 : ℝ) * Real.log (X : ℝ))) ^ 2) =
        256 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      field_simp
      ring
    linarith
  -- Bound 6: `(d / φ(d))^2 ≥ 1`.
  have hrat_ge1 : (1 : ℝ) ≤ ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
    have hle : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
    have h1 : (1 : ℝ) ≤ (d : ℝ) / (Nat.totient d : ℝ) := (one_le_div hphi_pos).mpr hle
    nlinarith
  have hcore := shifted_primes_selberg_core d X z M hd hd1 hz_ge1 hM_ge2 le_rfl
  have hXlog_nn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
  have herr_scaled : 16384 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
      16384 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc, mul_assoc]
    have h1 : (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤
        ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
      nlinarith
    linarith
  have hsum_coeff :
      (256 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) +
      2 * (16384 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ≤
      40000 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have hnn : 0 ≤ ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      positivity
    have h1 : 256 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        256 * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    have h2 : 16384 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        16384 * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    have h3 : 40000 * ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        40000 * (((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    linarith
  linarith

end SelbergSieve

section PigeonholeAndMain

/-- Pigeonhole principle for runs avoiding bad indices: if `N ≥ 1` and `bad` holds on `B`
indices in `{0, ..., N - 2}`, then there is a contiguous block `[m, m + k - 1] ⊆ [0, N - 1]`
containing no bad index in `[m, m + k - 2]` with `N ≤ (B + 1) * k`. -/
private lemma exists_good_run (N : ℕ) (hN : 1 ≤ N) (bad : ℕ → Prop) [DecidablePred bad] :
    ∃ m k : ℕ, m + k ≤ N ∧ (∀ i < k - 1, ¬ bad (m + i)) ∧
      N ≤ (((Finset.range (N - 1)).filter bad).card + 1) * k := by
  suffices h : ∀ (b N : ℕ), 1 ≤ N → ∀ (bad : ℕ → Prop) [DecidablePred bad],
      ((Finset.range (N - 1)).filter bad).card = b →
      ∃ m k : ℕ, m + k ≤ N ∧ (∀ i < k - 1, ¬ bad (m + i)) ∧ N ≤ (b + 1) * k by
    exact h _ N hN bad rfl
  intro b
  induction b with
  | zero =>
    intro N hN bad _ hcard
    refine ⟨0, N, by omega, ?_, by omega⟩
    intro i hi hbi
    rw [zero_add] at hbi
    have hmem : i ∈ (Finset.range (N - 1)).filter bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hbi⟩
    have hpos : 0 < ((Finset.range (N - 1)).filter bad).card := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  | succ b' ih =>
    intro N hN bad _ hcard
    set S := (Finset.range (N - 1)).filter bad
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set j := S.min' hne
    have hj_mem : j ∈ S := Finset.min'_mem S hne
    have hj_lt : j < N - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hmin : ∀ t < j, ¬ bad t := by
      intro t ht hbt
      have ht_mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbt⟩
      have := Finset.min'_le S t ht_mem
      omega
    set N' := N - (j + 1)
    have hN' : 1 ≤ N' := by omega
    let bad' : ℕ → Prop := fun t => bad (j + 1 + t)
    have hcard' : ((Finset.range (N' - 1)).filter bad').card = b' := by
      have hbij : ((Finset.range (N' - 1)).filter bad').card = (S.erase j).card := by
        refine Finset.card_bij (fun t _ => j + 1 + t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_range, bad'] at ht
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht.2⟩⟩
        · intro t₁ _ t₂ _ heq; omega
        · intro r hr
          rw [Finset.mem_erase] at hr
          have hr_mem := Finset.mem_filter.mp hr.2
          have hr_lt := Finset.mem_range.mp hr_mem.1
          have hj_le : j ≤ r := Finset.min'_le S r hr.2
          refine ⟨r - (j + 1), ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range, bad']
          exact ⟨by omega, by convert hr_mem.2 using 1; omega⟩
      rw [hbij, Finset.card_erase_of_mem hj_mem, hcard]
      omega
    obtain ⟨m', k', hmk', hgood', hlen'⟩ := ih N' hN' bad' hcard'
    by_cases hcmp : k' ≤ j + 1
    · refine ⟨0, j + 1, by omega, ?_, ?_⟩
      · intro i hi
        simpa using hmin i (by omega)
      · have h1 : N = (j + 1) + N' := by omega
        nlinarith
    · refine ⟨j + 1 + m', k', by omega, ?_, ?_⟩
      · intro i hi
        have := hgood' i hi
        dsimp only [bad'] at this
        simpa [add_assoc] using this
      · have h1 : N = (j + 1) + N' := by omega
        nlinarith

/--
It is well-known that the conjecture above is true when `c₁` is sufficiently small.
-/
theorem erdos_238.variants.small_c1 : ∀ c₂ > 0, ∀ᶠ c₁ in 𝓝[>] 0, ∀ᶠ (x : ℝ) in atTop, ∃ (k : ℕ),
    c₁ * log x < k ∧ ∃ f : Fin k → ℕ, ∃ m, (∀ i, f i ≤ x ∧ f i = (m + i.1).nth Nat.Prime)
    ∧ ∀ i : Fin (k - 1), c₂ < primeGap (m + i.1) := by
  intro c₂ _hc₂
  let D : ℕ := c₂
  let C_const : ℝ := 40000 * (D : ℝ) ^ 3 + 2
  have hC_pos : 0 < C_const := by dsimp only [C_const]; positivity
  let c₀ : ℝ := Real.log 2 / (2 * C_const)
  have hc₀_pos : 0 < c₀ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hc₀_pos) ?_
  intro c₁ hc₁
  have hc₁_lt : c₁ < c₀ := hc₁.2
  filter_upwards [eventually_ge_atTop (100000 : ℝ)] with x hx
  set X : ℕ := ⌊x⌋₊
  have hX_ge : 65536 ≤ X := Nat.le_floor (by norm_num; linarith)
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_X1 : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hx_pos : 0 < x := by linarith
  -- Step 1: `N = π(X)` satisfies Chebyshev's lower bound `X * log 2 / log X ≤ N` and `1 ≤ N`.
  set N : ℕ := Nat.primeCounting X
  have hN_ge_cheb : (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤ (N : ℝ) :=
    Chebyshev.pi_ge_of_four_le (by omega)
  have hN_ge1 : 1 ≤ N := by
    have hpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge_cheb
    exact_mod_cast (Nat.pos_of_ne_zero (by intro h; rw [h, Nat.cast_zero] at hpos; linarith) : 0 < N)
  -- Step 2: Apply pigeonhole to `bad j := primeGap j ≤ c₂`.
  let bad : ℕ → Prop := fun j => primeGap j ≤ c₂
  obtain ⟨m, k, hmk, hgood, hN_le⟩ := exists_good_run N hN_ge1 bad
  set B : ℕ := ((Finset.range (N - 1)).filter bad).card
  -- Step 3: Bound `B` via the Selberg shifted-prime sieve (`shifted_primes_selberg_bound`).
  have hB_nat : B ≤ 1 + ∑ d ∈ (Finset.Icc 1 D).filter (2 ∣ ·),
      ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + d).Prime)).card := by
    let S := (Finset.range (N - 1)).filter bad
    let S0 := S.filter (· = 0)
    let Spos := S.filter (0 < ·)
    have hsplit : S.card = S0.card + Spos.card := by
      have hu : S = S0 ∪ Spos := by
        ext j; simp only [S0, Spos, Finset.mem_union, Finset.mem_filter]
        by_cases hj : j = 0 <;> simp [hj]
        intro _; omega
      have hd : Disjoint S0 Spos := by
        rw [Finset.disjoint_left]
        intro j h1 h2; simp only [S0, Spos, Finset.mem_filter] at h1 h2; omega
      rw [hu, Finset.card_union_of_disjoint hd]
    have hS0 : S0.card ≤ 1 := by
      have hsub : S0 ⊆ {0} := by
        intro j hj; simp only [S0, Finset.mem_filter, Finset.mem_singleton] at hj ⊢; exact hj.2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hSpos : Spos.card ≤ ∑ d ∈ (Finset.Icc 1 D).filter (2 ∣ ·),
        ((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + d).Prime)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn
        (fun j : ℕ => (⟨primeGap j, j.nth Nat.Prime⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Spos, S, Finset.mem_filter, Finset.mem_range, bad,
          Finset.mem_sigma, Finset.mem_Icc] at hj ⊢
        obtain ⟨⟨hj_lt, hj_bad⟩, hj_pos⟩ := hj
        have hp_pr : (j.nth Nat.Prime).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
        have hq_pr : ((j + 1).nth Nat.Prime).Prime :=
          Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (j + 1)
        have hp_lt_q : j.nth Nat.Prime < (j + 1).nth Nat.Prime :=
          Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
        have h2_lt_p : 2 < j.nth Nat.Prime := by
          have h0 : (0 : ℕ).nth Nat.Prime = 2 := Nat.nth_prime_zero_eq_two
          rw [← h0]
          exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hj_pos
        have hp_odd : j.nth Nat.Prime % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
        have hq_odd : (j + 1).nth Nat.Prime % 2 = 1 := hq_pr.eq_two_or_odd.resolve_left (by omega)
        have hd_pos : 1 ≤ primeGap j := by dsimp only [primeGap]; omega
        have hd_le_D : primeGap j ≤ D := hj_bad
        have hd_even : 2 ∣ primeGap j := by dsimp only [primeGap]; omega
        have hp_le_X : j.nth Nat.Prime ≤ X := by
          have hlt_cnt : j < Nat.count Nat.Prime (X + 1) := by
            change j < N; omega
          have hlt := Nat.nth_lt_of_lt_count hlt_cnt
          omega
        have hadd : j.nth Nat.Prime + primeGap j = (j + 1).nth Nat.Prime := by
          dsimp only [primeGap]; omega
        exact ⟨⟨⟨hd_pos, hd_le_D⟩, hd_even⟩, ⟨⟨hp_pr.one_lt.le, hp_le_X⟩, hp_pr, by rw [hadd]; exact hq_pr⟩⟩
      · intro j₁ _ j₂ _ heq
        have hsnd : j₁.nth Nat.Prime = j₂.nth Nat.Prime := by simpa using congrArg Sigma.snd heq
        exact Nat.nth_injective Nat.infinite_setOfPred_prime hsnd
    change S.card ≤ _
    omega
  have hB_real : (B : ℝ) ≤ 1 + 40000 * (D : ℝ) ^ 3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    have h1 : (B : ℝ) ≤ 1 + ∑ d ∈ (Finset.Icc 1 D).filter (2 ∣ ·),
        (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) := by
      exact_mod_cast hB_nat
    have h2 : ∑ d ∈ (Finset.Icc 1 D).filter (2 ∣ ·),
          (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) ≤
        40000 * (D : ℝ) ^ 3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
      calc ∑ d ∈ (Finset.Icc 1 D).filter (2 ∣ ·),
              (((Finset.Icc 1 X).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
          ≤ ∑ d ∈ (Finset.Icc 1 D).filter (2 ∣ ·),
              40000 * (D : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hd
            have hsel := shifted_primes_selberg_bound d X hd.2 hd.1.1 hX_ge
            have hrat : (d : ℝ) / (Nat.totient d : ℝ) ≤ (D : ℝ) := by
              have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr (by omega)
              have hdD : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd.1.2
              exact (div_le_self (by positivity) hphi1).trans hdD
            have hsq : ((d : ℝ) / (Nat.totient d : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hrat 2
            exact hsel.trans (by gcongr)
        _ = (((Finset.Icc 1 D).filter (2 ∣ ·)).card : ℝ) *
              (40000 * (D : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (40000 * (D : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
            gcongr
            have hc : ((Finset.Icc 1 D).filter (2 ∣ ·)).card ≤ D := by
              calc ((Finset.Icc 1 D).filter (2 ∣ ·)).card
                  ≤ (Finset.Icc 1 D).card := Finset.card_filter_le _ _
                _ = D := by simp
            exact_mod_cast hc
        _ = 40000 * (D : ℝ) ^ 3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    linarith
  -- Step 4: Show `1 ≤ X / (log X)^2` so `B + 1 ≤ C_const * X / (log X)^2`.
  have hXlog2_ge1 : (1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
    rw [one_le_div (by positivity)]
    have hlog_le : Real.log (X : ℝ) ≤ 8 * (X : ℝ) ^ (1 / 8 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ))
      rw [Real.log_rpow hX_pos] at h
      linarith
    have hsq : (Real.log (X : ℝ)) ^ 2 ≤ 64 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlogX_pos.le hlog_le 2
      have h2 : (8 * (X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 64 * ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := by ring
      have h3 : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      linarith
    have h64 : 64 * (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) := by
      have hX34 : (64 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
        have h65 : ((2 : ℝ) ^ (16 : ℕ)) ≤ (X : ℝ) := by norm_num; exact_mod_cast hX_ge
        calc (64 : ℝ) ≤ ((2 : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h65 (by norm_num)
      have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      nlinarith [Real.rpow_nonneg hX_pos.le (1 / 4 : ℝ)]
    linarith
  have hB1_le : (B : ℝ) + 1 ≤ C_const * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by
    dsimp only [C_const]
    have hrew : 40000 * (D : ℝ) ^ 3 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        40000 * (D : ℝ) ^ 3 * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2) := by ring
    linarith
  -- Step 5: Deduce `c₁ * log x < k` and construct `f : Fin k → ℕ`.
  have hk_ge : (Real.log 2 / C_const) * Real.log (X : ℝ) ≤ (k : ℝ) := by
    have hN_leR : (N : ℝ) ≤ ((B : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hN_le
    have hchain : (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤
        (C_const * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) * (k : ℝ) := by
      calc (X : ℝ) * Real.log 2 / Real.log (X : ℝ)
          ≤ (N : ℝ) := hN_ge_cheb
        _ ≤ ((B : ℝ) + 1) * (k : ℝ) := hN_leR
        _ ≤ (C_const * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) * (k : ℝ) := by gcongr
    have hpos_fac : 0 < (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by positivity
    have hmul : ((Real.log 2 / C_const) * Real.log (X : ℝ)) * (C_const * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) ≤
        (k : ℝ) * (C_const * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) := by
      have hlhs : ((Real.log 2 / C_const) * Real.log (X : ℝ)) * (C_const * ((X : ℝ) / (Real.log (X : ℝ)) ^ 2)) =
          (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := by
        field_simp
      linarith
    exact le_of_mul_le_mul_right hmul (mul_pos hC_pos hpos_fac)
  have hlogx_le : Real.log x ≤ 2 * Real.log (X : ℝ) := by
    have hx_le_X2 : x ≤ (X : ℝ) ^ 2 := by
      have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
      nlinarith
    calc Real.log x ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hx_pos hx_le_X2
      _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; ring
  have hc₁_logx_lt_k : c₁ * Real.log x < (k : ℝ) := by
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1 : c₁ * Real.log x < c₀ * Real.log x := mul_lt_mul_of_pos_right hc₁_lt hlogx_pos
    have h2 : c₀ * Real.log x ≤ c₀ * (2 * Real.log (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogx_le hc₀_pos.le
    have h3 : c₀ * (2 * Real.log (X : ℝ)) = (Real.log 2 / C_const) * Real.log (X : ℝ) := by
      dsimp only [c₀]; field_simp
    linarith
  refine ⟨k, hc₁_logx_lt_k, fun i => (m + i.1).nth Nat.Prime, m, ?_, ?_⟩
  · intro i
    refine ⟨?_, rfl⟩
    have hlt_cnt : m + i.1 < Nat.count Nat.Prime (X + 1) := by
      change m + i.1 < N; omega
    have hlt : (m + i.1).nth Nat.Prime < X + 1 := Nat.nth_lt_of_lt_count hlt_cnt
    have hle : ((m + i.1).nth Nat.Prime : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : (m + i.1).nth Nat.Prime ≤ X)
    exact hle.trans hX_le_x
  · intro i
    have hnb := hgood i.1 i.2
    dsimp only [bad] at hnb
    omega

end PigeonholeAndMain

end Erdos238
