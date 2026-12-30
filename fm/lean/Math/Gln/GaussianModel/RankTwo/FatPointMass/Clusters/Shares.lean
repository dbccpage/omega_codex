import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.DirectionComparison
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Digits

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Rows Filter Topology Finset Lin.Sub ValuedField
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {n m ρ : ℕ}

section
variable {p : RayPrime} {y : ℕ}

theorem not_dvd_sub {x y : ℕ} (h : y % p ≠ x % p) : ¬((p : ℕ) : ℤ) ∣ y - x := fun d => h (Nat.modEq_iff_dvd.2 d).symm

theorem apart_inv {x : α → ℕ} {E} (h : ∀ a, y % p ≠ x a % p) (e : α → α → ℕ) (l : ∀ a, ∑ b, e a b ≤ E)
    (k : Pairwise fun a b => ∃ u : ℤ, ¬((p : ℕ) : ℤ) ∣ u ∧ (x b - x a : Qbar) = (p : ℕ) ^ e a b * u) : Apart (IntegralAtPrime W p) p univ (fun a => (y - x a : Qbar)⁻¹) E := by
  have z {u : ℤ} (h : ¬((p : ℕ) : ℤ) ∣ u) : (u : Qbar) ≠ 0 := Int.cast_ne_zero.2 fun e => h (e ▸ dvd_zero _)
  refine ⟨fun a _ => by simpa using powers_inv (W := W) (not_dvd_sub (h a)), fun a _ => ⟨e a, l a, fun b _ n => ?_⟩⟩
  obtain ⟨u, d, q⟩ := k n.symm
  refine ⟨_, (((Powers.nat y).sub (.nat (x a))).mul ((Powers.nat y).sub (.nat (x b)))).mul (powers_inv d), ?_⟩
  have a := z (not_dvd_sub (h a)); have b := z (not_dvd_sub (h b)); have := z d
  push_cast at a b; field_simp; linear_combination q

theorem Apart.unit {α : Type} {s : Finset α} {c E} (h : Apart (IntegralAtPrime W p) p s c E) : Apart (IntegralAtPrime W p) p s (fun a => intEmb p.gen / (p : ℕ) * (intEmb auxMu)⁻¹ * c a) E := by
  refine ⟨fun j m => (powers_gen_div.mul (powers_intEmb_inv p.mu_notMem)).mul (h.1 j m), fun j m => (h.2 j m).imp fun e ⟨l, k⟩ => ⟨l, fun i m n => ?_⟩⟩
  obtain ⟨u, o, q⟩ := k i m n
  have : intEmb p.gen ≠ 0 := by simp [intEmb]
  have := p.2.ne_zero; have := intEmb_ne_zero p.mu_notMem
  exact ⟨_, (powers_div_gen.mul (powers_intEmb auxMu)).mul o, by rw [← q]; field_simp⟩

theorem splice_residue (r : 0 < ρ) (x t) : splice (p.1 ^ ρ) x t % p = x % p := Nat.ModEq.of_dvd (dvd_pow_self _ r.ne') splice_mod

theorem apart_discs (r : 0 < ρ) {x : Fin n → ℕ} {t : Fin n → Fin m → ℕ} (h : ∀ j, y % p ≠ x j % p) (k : Pairwise fun a b => x b % p ≠ x a % p)
    (d : ∀ j, Pairwise fun a b => t j b / p.1 ^ ρ % p ≠ t j a / p.1 ^ ρ % p) :
    Apart (IntegralAtPrime W p) p univ (fun a : _ × _ => (y - splice (p.1 ^ ρ) (x a.1) (t a.1 a.2) : Qbar)⁻¹) (m * ρ) := by
  refine apart_inv (by simp [splice_residue r, h]) (fun a b => if a.1 = b.1 then ρ else 0) (by simp [Fintype.sum_prod_type_right]) ?_
  rintro ⟨i, a⟩ ⟨j, b⟩ n
  obtain rfl | e := eq_or_ne i j
  · exact ⟨_, not_dvd_sub (d i (by simpa using n : a ≠ b)), by simp only [Int.cast_sub, Int.cast_natCast]; simp [splice, mul_sub]⟩
  · exact ⟨_, not_dvd_sub (x := splice (p.1 ^ ρ) (x i) (t i a)) (y := splice (p.1 ^ ρ) (x j) (t j b)) (by simpa only [splice_residue r] using k e), by simp [e]⟩

end

variable [Sheaves L] [Places L] {F : Far W} {A : F.I → Lattices.G × Qbar → L.Sub Unit} {S : Set Site} {d r θ u : ℝ}

variable (F A) in
abbrev shareAt (J : (F.K.Red θ).Sub Unit) (z : F.Pt) : ℝ := exc J (redMod θ (F.limit.lim fun i => A i (z i)))

@[fun_prop] theorem bdd_shareAt (J : (F.K.Red θ).Sub Unit) : Bdd (shareAt F A J) := .exc ..

variable (s : S.Countable) (on : ∀ i z, On S (A i z)) (rank : ∀ i z, rk (A i z) = 1 - r) (hρ : 0 < ρ) (hu : 0 < u) (le : 2 * ρ * u ≤ θ)
include s on rank hρ hu le

theorem exists_directions (J : (F.K.Red θ).Sub Unit) : ∃ T : Set Site, T.Countable ∧ ∀ (Φ : Frame W (.N τ)) {k m : ℕ} {γ : ℝ}, Disjoint T Φ.sites → n * u ≤ k →
    0 < m → 0 < γ → ∀ (Λ y) {X : Fin n → _}, (Pairwise fun a b => Differ F 0 (X a) (X b)) → (∀ j, Differ F 0 (X j) y) →
    ∃ z : Fin n × Fin m ⊕ Fin n × Fin m → F.I → ℕ, (∀ᶠ i in F.𝒰, ∀ a, y i % F.p i ≠ z a i % F.p i) ∧
      θ * (n * u) * ((F.slope fun x => shareAt F A J (F.point Λ y x)) - γ) + n * u * r * (θ - 2 * ρ * u) ≤
        θ * u * ∑ j, ((F.slope fun t => shareAt F A J (F.point Λ y (inDisc F ρ (X j) t))) + γ) + len (ball 0) (ball θ ⊔ univ.inf fun a => ball (θ + n * u) ⊔
          sub (F.explicit Φ (Fin k) (u / m) (fun i => intEmb (F.p i).gen / (intEmb auxMu * (y i - z a i))) ⊔ (F.limit.lim fun i => A i (F.point Λ y (z a) i)).pow _)) := by
  have o : 0 < θ := le.trans_lt' (by positivity)
  obtain ⟨T, c, compare⟩ := exists_compare (v := n * u) F o (by positivity) J
  refine ⟨_, s.union c, fun Φ k m γ fresh hk hm g Λ y X differ off => ?_⟩
  rw [Set.disjoint_union_left] at fresh
  choose t low dt using fun j => exists_differ F (Fin m) ρ
    (F.slope.frequently_lt_const (f := fun t => shareAt F A J (F.point Λ y (inDisc F ρ (X j) t))) (lt_add_of_pos_right _ g) (.exc ..))
  obtain ⟨x, high, dx⟩ := exists_differ F (Fin n × Fin m) 0
    ((F.slope.frequently_const_lt (f := fun x => shareAt F A J (F.point Λ y x)) (sub_lt_self _ g) (.exc ..)).and_eventually (ae_differ F 0 y))
  let z := Sum.elim (fun a : _ × _ => inDisc F ρ (X a.1) (t a.1 a.2)) x
  have off : ∀ᶠ i in F.𝒰, (∀ j, y i % F.p i ≠ X j i % F.p i) ∧ ∀ a, y i % F.p i ≠ x a i % F.p i :=
    (eventually_all.2 fun j => by simpa [Differ] using off j).and (eventually_all.2 fun a => by simpa [Differ, eq_comm] using (high a).2)
  refine ⟨z, off.mono fun i h => by simp [z, splice_residue hρ, h], ?_⟩
  have E : 2 * (m * ρ : ℕ) * (u / m) = 2 * ρ * u := by push_cast; field_simp
  have all {α : Type} [Finite α] {ρ} {x : α → _} (h : Pairwise fun a b => Differ F ρ (x a) (x b)) :=
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 (@h a b)
  have _ a := HasLim.of_on s fun i => on i (F.point Λ y (z a) i)
  have := compare Φ (Fin k) (ε := u / m) (E := m * ρ) (fun a i => intEmb (F.p i).gen / (F.p i : ℕ) * (intEmb auxMu)⁻¹ * (y i - z a i : Qbar)⁻¹) (fun a i => A i (F.point Λ y (z a) i)) fresh.2
    (by simpa) (by positivity) (by simp; field_simp) (E.trans_le le) (fun _ _ => On.compl (on ..) fresh.1.symm) (fun _ _ => rank ..) (by
      filter_upwards [off, all differ, all dx, eventually_all.2 fun j => all (dt j)] with i h a b c
      simp only [pow_zero, Nat.div_one] at a b
      simp only [z, Sum.elim_inl, Sum.elim_inr, inDisc]
      exact ⟨.unit (apart_discs (x := (X · i)) (t := (t · · i)) hρ h.1 a c), .unit <| apart_inv (x := (x · i)) h.2 0 (by simp) fun _ _ n => ⟨_, not_dvd_sub (b _ _ n), by simp⟩⟩)
  have dir i (x : Qbar) : (F.p i : ℕ) * (intEmb (F.p i).gen / (F.p i : ℕ) * (intEmb auxMu)⁻¹ * x⁻¹) = intEmb (F.p i).gen / (intEmb auxMu * x) := by have := (F.p i).2.ne_zero; field_simp
  simp only [E, dir] at this
  refine (add_le_add ?_ le_rfl).trans (this.trans (add_le_add ?_ le_rfl))
  · exact le_of_eq_of_le (by simp; field_simp) (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun a => shareAt F A J (F.point Λ y (x a))) fun a _ => (high a).1.le) (by positivity))
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum (f := fun a => shareAt F A J (F.point Λ y (z (.inl a)))) fun a _ => (low a.1 a.2).le) (by positivity)).trans_eq ?_
    simp only [Fintype.sum_prod_type_right, sum_const, card_fin, nsmul_eq_mul]; field_simp

theorem share_le_discs (bezout : F.Bezout ⊤ (fun z => F.limit.lim fun i => A i (z i)) d) (row : F.IsRandomRow F.w fun z i => (z i).1) (hn : 0 < n)
    {X : _ → Fin n → F.I → ℕ} (differ : ∀ Λ, Pairwise fun a b => Differ F 0 (X Λ a) (X Λ b)) (J : (F.K.Red θ).Sub Unit) : F.w (shareAt F A J) ≤
    (∑ j, F.lattice fun Λ => F.slope fun y => F.slope fun t => shareAt F A J (F.point Λ y (inDisc F ρ (X Λ j) t))) / n + (2 * ρ * u * r / θ + (θ * r + d) / (n * u)) := by
  have o : 0 < θ := le.trans_lt' (by positivity)
  refine le_of_forall_pos_le_add fun γ g => ?_
  obtain ⟨T, t, e, he, bezout⟩ := bezout (θ + n * u) (by positivity) (2 * (n * u)) (θ * (n * u) * (γ / 3)) (by positivity) θ o.le (ball 0) le_rfl (ball θ)
    (ball_le_ball o.le) (by simp)
  obtain ⟨U, c, h⟩ := exists_directions (n := n) s on rank hρ hu le J
  obtain ⟨Φ, fresh⟩ := Frame.exists_fresh (.N τ) W (t.union c)
  rw [Set.disjoint_union_left] at fresh
  obtain ⟨⟨k, hk⟩, m, big⟩ := And.intro (exists_nat_ge (θ + n * u + 1)) (exists_nat_gt (u / e))
  have hm : (0 : ℝ) < m := big.trans' (by positivity)
  choose! z onRow key using fun Λ y => h Φ (k := k) fresh.2 (by linarith) (Nat.cast_pos.1 hm) (by positivity : 0 < γ / 3) Λ y (differ Λ)
  have off : ∀ᶠ ω in (F.lattice.prod F.slope).ae, ∀ j, Differ F 0 (X ω.1 j) ω.2 :=
    Weight.ae_bind _ <| .of_forall fun Λ => by rw [Weight.ae_map, eventually_map]; exact eventually_all.2 fun j => ae_differ F 0 (X Λ j)
  let R : F.Row ⊤ ((F.I → Lattices.Lat) × (F.I → ℕ)) _ :=
    { mean := F.lattice.prod F.slope
      basis ω i := rowBasis (ω.1 i) (ω.2 i)
      dir ω a i := intEmb (F.p i).gen / (intEmb auxMu * (ω.2 i - z ω.1 ω.2 a i))
      random f a C b := by simpa [Far.w_apply, crossing] using row f a C b
      onRow a := off.mono fun ω h => (onRow _ _ h).mono fun i h => ⟨1, auxMu * (ω.2 i - z ω.1 ω.2 a i : ℤ),
        (F.p i).ideal.isPrime.mul_notMem (F.p i).mu_notMem fun d => not_dvd_sub (h a) (by
          simpa using ((F.p i).intCast_mem_pow (k := 1)).1 (by rwa [pow_one])), by simp⟩
      mem _ := tendsto_top
      gauss := tendsto_top }
  have mean := bezout Φ fresh.1.symm (Fin k) (by simpa) (u / m) (by positivity) (by simpa using ((div_lt_comm₀ he hm).1 big).le) R (le_of_eq (by simp; field_simp; ring))
  have gauss (z : F.Pt) : len (ball 0) (ball θ ⊔ sub (F.limit.lim fun i => A i (z i))) = r * θ := by
    have := HasLim.of_on s fun i => on i (z i)
    rw [← div_eq_iff o.ne', sup_comm, ← top_inf_eq (ball 0), ← excess_fibMod _ _]
    simp [excess_eq_rank_sub_rank_inf₂, F.limit.rk_lim_eq (X := fun i => A i (z i)) (c := 1 - r) (by simp [rank])]
  let ℓ ω := len (ball 0) (ball θ ⊔ R.van Φ (Fin k) (u / m) (fun z => F.limit.lim fun i => A i (z i)) (θ + n * u) ω)
  have b : Bdd ℓ := .of_mem fun _ => ⟨len_nonneg .., len_le_mul_card o.le (by simp)⟩
  have mean : (F.lattice.prod F.slope fun ω => ℓ ω - (θ + n * u) * (r * θ)) ≤ θ * d + θ * (n * u) * (γ / 3) :=
    (R.mean.mono fun _ => le_posPart _).trans (by simpa [gauss, -posPart_eq_self] using mean)
  replace key : ∀ᶠ ω in (F.lattice.prod F.slope).ae, θ * (n * u) * ((F.slope fun x => shareAt F A J (F.point ω.1 ω.2 x)) - γ / 3) + n * u * r * (θ - 2 * ρ * u) ≤
    θ * u * ∑ j, ((F.slope fun t => shareAt F A J (F.point ω.1 ω.2 (inDisc F ρ (X ω.1 j) t))) + γ / 3) + ℓ ω := off.mono fun _ => key _ _
  clear_value ℓ
  replace key := Weight.mono_ae _ key
  simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq, sum_add_distrib, sum_const, card_fin,
    nsmul_eq_mul, one_mul] at key mean
  generalize F.lattice.prod F.slope ℓ = x at key mean
  simp only [Weight.prod_apply, ← F.w_apply] at key
  field_simp; linarith only [key, mean]

end RankTwoForms.Mass.Discs
