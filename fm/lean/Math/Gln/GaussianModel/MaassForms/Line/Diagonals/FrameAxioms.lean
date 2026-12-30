import Gln.GaussianModel.MaassForms.Line.Diagonals.ProfilePolynomial

noncomputable section
namespace Maass.Line.Diagonals
open GaussianFoundations Adic Filter Topology Polynomial Module Function Quadratic
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' : Frame k (Shift ℓ) (Plane ℓ)} {A B D D' : Div ℓ} {α : Profile (Shift ℓ)}

variable (r F) in
theorem exists_quotient (g i) (D A : Div ℓ) {δ : ℝ} (p : 0 < δ) : ∃ n, eqn r F g (D + A.lower δ) i = eqn r F g D i * F.zeros n ∧
    ∀ a, n a ≠ 0 → a ∈ disc ℓ (r i) ∧ 0 < A ((g i)⁻¹ • addr ℓ a) ∧ n a ≤ (A ((g i)⁻¹ • addr ℓ a) - δ) * σ.N i + 1 := by
  obtain ⟨n, e⟩ := exists_add_of_le (orders_mono (r := r i) (N := σ.N i) le_rfl (le_self_add (a := g i • D) (b := g i • A.lower δ)))
  refine ⟨n, by rw [eqn, smul_add, e, F.zeros_add, eqn], fun a z => ?_⟩
  replace e := DFunLike.congr_fun e a
  obtain ⟨m, l⟩ : a ∈ disc ℓ (r i) ∧ δ < A ((g i)⁻¹ • addr ℓ a) := by
    by_contra! h
    by_cases m : a ∈ disc ℓ (r i) <;> simp [orders_apply, m, h, p.le] at e <;> omega
  have u := e ▸ orders_add_le
  rw [Finsupp.add_apply, add_assoc, add_le_add_iff_left] at u
  exact ⟨m, p.trans l, by grw [u, Nat.cast_add, orders_le]; simp [p.le, l.le]⟩

theorem finrank_le_of_le_sup {V : Type} [AddCommGroup V] [Module E V] {M I Z : Submodule E V} [Module.Finite E M] [Module.Finite E Z] (l : M ≤ I ⊔ Z) :
    finrank E M ≤ finrank E Z + finrank E ↥(M ⊓ I) := by
  rw [← (I.mkQ.domRestrict M).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, I.ker_mkQ,
    ← M.finrank_map_subtype_eq, M.map_comap_subtype, add_le_add_iff_right]
  exact (Submodule.finrank_mono (by simpa [Submodule.map_le_iff_le_comap])).trans (Z.finrank_map_le I.mkQ)

theorem IsAxes.exists_remainders {R : Type} [CommRing R] [Algebra E R] {x y : R} (o : IsAxes E x y) (f : E) {P A H H' : E[X]} (p : P.Monic) (a : A.Monic)
    (u : H.Monic) (u' : H'.Monic) (d d' : ℕ) : ∃ Z : Submodule E R, Module.Finite E Z ∧
      finrank E Z ≤ P.natDegree * (d - H.natDegree + (d' - H'.natDegree) + 1 - A.natDegree) ∧
      ∀ G G' : E[X], aeval x G * aeval y G' ∈ Ideal.span {aeval (x - f • y) P, aeval y A} →
        tens x y (multiples (H * G) d) (multiples (H' * G') d') ≤ (Ideal.span {aeval (x - f • y) P}).restrictScalars E ⊔ Z := by
  let Z := tens (x - f • y) y (degreeLT E P.natDegree) (multiples A (d - H.natDegree + (d' - H'.natDegree) + 1))
  refine ⟨Z.map (.mulLeft E (aeval x H * aeval y H')), inferInstance,
    by grw [Z.finrank_map_le, (o.shear f).finrank_tens, finrank_degreeLT, finrank_multiples a], fun G G' i => tens_le.2 fun g m h n => ?_⟩
  have s {H G g : E[X]} {d} (u : H.Monic) (m : g ∈ multiples (H * G) d) : ∃ h ∈ multiples G (d - H.natDegree), g = H * h := by
    obtain ⟨h, a, rfl⟩ := (multiples_eq u d).le (multiples_mono (dvd_mul_right ..) le_rfl m)
    exact ⟨h, mem_multiples.2 ⟨mem_degreeLT.1 a, (mul_dvd_mul_iff_left u.ne_zero).1 (mem_multiples.1 m).2⟩, rfl⟩
  obtain ⟨g, b, rfl⟩ := s u m
  obtain ⟨h, c, rfl⟩ := s u' n
  obtain ⟨q, m, v⟩ := o.divide_form (M := Z) f p a (tens_le_total (mem_tens b c))
    (Ideal.mem_of_dvd _ (mul_dvd_mul (_root_.map_dvd _ (mem_multiples.1 b).2) (_root_.map_dvd _ (mem_multiples.1 c).2)) i) fun g h a b c =>
      mem_tens (mem_degreeLT.2 (degree_le_natDegree.trans_lt (mod_cast a))) (mem_multiples.2 ⟨degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega)), b⟩)
  exact Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton.2 (v.mul_left (aeval x H * aeval y H')), _, ⟨q, m, rfl⟩,
    by simp only [LinearMap.mulLeft_apply, map_mul]; ring⟩

namespace Pair
variable (P : Pair r F 𝒜 T T') {M : σ → Submodule E E[X][X]} {ψ : Profile F.Affine} {π : σ → E[X][X]} {n : σ → ℕ}

def diag (π : σ → E[X][X]) (i : σ) : Submodule E E[X][X] := P.rect 0 0 i ⊓ (Ideal.span {π i}).restrictScalars E

theorem mem_diag {i p} : p ∈ P.diag π i ↔ p ∈ P.rect 0 0 i ∧ π i ∣ p := and_congr_right' Ideal.mem_span_singleton

namespace Cuts
variable {P} (c : P.Cuts ψ π n)
include c

theorem le_box {A B} (b : IsBox ψ A B) (l : ∀ i, ∀ p ∈ M i, p ∈ P.rect D D' i ∧ aeval (ζ E) (eqn r F P.g D i) * aeval (ζ' E) (eqn r F P.g' D' i) * π i ∣ p) :
    P.red M ≤ (T.sub D).box (T'.sub D') (F.toDiv A) (F.toDiv B) := by
  refine ge_of_tendsto (((((T.sub D).tendsto_K_lower _).inf_nhds tendsto_const_nhds).sup_nhds
    (tendsto_const_nhds.inf_nhds ((T'.sub D').tendsto_K_lower _))).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := .Ioi 0) fun δ (p : 0 < δ) => ?_)
  simp only [Frame.sub_K, add_zero]
  rw [← P.red_box le_self_add le_self_add]; apply P.red_mono
  obtain ⟨C, o⟩ := c.order
  filter_upwards [(σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop (C / 2 + 1)] with i big q m
  obtain ⟨m, q, rfl⟩ := l i q m
  refine (axes E).mem_box monic_eqn monic_eqn (eqn_dvd le_self_add) m ?_
  obtain ⟨n, e, h⟩ := exists_quotient r F P.g i D (F.toDiv A) p
  obtain ⟨n', e', h'⟩ := exists_quotient r F P.g' i D' (F.toDiv B) p
  obtain ⟨u, v, s⟩ := Ideal.mem_span_pair.1 (mem_span_zeros (F := F) (x := ζ E) (y := ζ' E) (p := π i) (n := n) (n' := n') fun a a' z z' => by
    obtain ⟨m, p, l⟩ := h a z
    obtain ⟨m', p', l'⟩ := h' a' z'
    obtain ⟨j, t, o⟩ := o i a m a' m'
    grw [← b _ _ p p'] at t
    rw [coe_toDiv] at l l'
    exact Ideal.pow_le_pow_right (by rify; linarith) o)
  exact Ideal.mem_span_pair.2 ⟨u * q * aeval (ζ' E) (eqn r F P.g' D' i), v * q * aeval (ζ E) (eqn r F P.g D i), by rw [e, e', ← s, map_mul, map_mul]; ring⟩

theorem le_D : P.red (P.diag π) ≤ (F.lift T).D (F.lift T') ψ := (Frame.le_D ..).2 fun A B b => by
  simpa [lift_box] using c.le_box (D := 0) (D' := 0) (M := P.diag π) b (by simp [mem_diag])

theorem D_inf (D D') : (∀ A B, IsBox ψ A B → (F.lift T).D (F.lift T') ψ ⊓ (T.K D ⊓ T'.K D') ≤ (T.sub D).box (T'.sub D') (F.toDiv A) (F.toDiv B)) ∧
    (F.lift T).D (F.lift T') ψ ⊓ (T.K D ⊓ T'.K D') ≤ P.red (P.diag π) ∧ rk ((F.lift T).D (F.lift T') ψ ⊓ (T.K D ⊓ T'.K D')) =
      T.unit * T'.unit * (max (T.width - D.mass - ψ.mass) 0 * max (T'.width - D'.mass - ψ.mass) 0) := by
  let M i := (multiples (eqn r F P.g D i) (P.d i - n i) ⊠ multiples (eqn r F P.g' D' i) (P.d' i - n i)).map (.mulLeft E (π i))
  have l (i) : ∀ p ∈ M i, p ∈ P.rect D D' i ∧ aeval (ζ E) (eqn r F P.g D i) * aeval (ζ' E) (eqn r F P.g' D' i) * π i ∣ p := by
    rintro _ ⟨q, m, rfl⟩
    refine ⟨total_mul_mem_sub (c.total i) m, mul_comm (π i) _ ▸ mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 ?_)⟩
    exact tens_induction (M := (Ideal.span _).restrictScalars E) .id m fun g a h b =>
      Ideal.mem_span_singleton.2 (mul_dvd_mul (_root_.map_dvd _ (mem_multiples.1 a).2) (_root_.map_dvd _ (mem_multiples.1 b).2))
  have a : P.red M ≤ P.red (P.diag π) :=
    P.red_mono (.of_forall fun i p m => P.mem_diag.2 ⟨P.rect_le _ _ i (l i p m).1, dvd_of_mul_left_dvd (l i p m).2⟩)
  have b := P.rk_red (M := M) (fun i p m => P.rect_le _ _ i (l i p m).1) ((P.mass.sub c.mass).sub (.eqn F P.level P.g D))
    ((P.mass'.sub c.mass).sub (.eqn F P.level P.g' D')) fun i => by
      rw [← (Submodule.equivMapOfInjective (.mulLeft E (π i)) (mul_right_injective₀ (c.ne_zero i)) _).finrank_eq, (axes E).finrank_tens,
        finrank_multiples monic_eqn, finrank_multiples monic_eqn]
  have s (w) (D : Div ℓ) : max (max (w - ψ.mass) 0 - D.mass) 0 = max (w - D.mass - ψ.mass) 0 := by have := D.mass_nonneg; grind
  rw [s, s] at b
  rw [← eq_of_le_of_rk_le (le_inf (a.trans c.le_D) (P.red_rect D D' ▸ P.red_mono (.of_forall fun i p m => (l i p m).1)))
    (by simpa [b] using Frame.rk_D_inf_le (T := F.lift T) (T' := F.lift T') P.disjoint ψ (F.toDiv.symm D) (F.toDiv.symm D'))]
  exact ⟨fun A B h => c.le_box h l, a, b⟩

theorem red_diag : P.red (P.diag π) = (F.lift T).D (F.lift T') ψ :=
  c.le_D.antisymm ((le_inf le_rfl (Frame.D_le ..)).trans (c.D_inf 0 0).2.1)

end Cuts

include P in
theorem excess_box_le (l : A ≤ B) (h : Margin α A B) : exc ((T.sub D).box (T'.sub D') B B) (T.D T' α) ≤
    T.unit * T'.unit * (α.mass * max (max (T.width - D.mass) 0 + max (T'.width - D'.mass) 0 + 0 - A.mass) 0) := by
  simp only [Frame.box, Frame.sub_K, add_zero D, add_zero D']
  rw [← P.red_box le_self_add le_self_add, ← F.lift_D, ← (P.cuts_lines 1 α).red_diag, ← α.mass_about (0 : Plane ℓ)]
  have s (i) := sup_le (P.rect_le (D + B) D' i) (P.rect_le D (D' + B) i)
  refine P.excess_reduction_le_mul s (d := fun i => (P.lines 1 α i).natDegree) (.eqn F P.level ..) ((((((P.mass.sub (.eqn F P.level P.g D)).add
    (P.mass'.sub (.eqn F P.level P.g' D'))).add (.const P.level 1)).sub (.eqn F P.level P.g' A)))) fun i => ?_
  rw [diag, ← inf_assoc, inf_of_le_left (s i)]
  obtain ⟨Z, _, z, key⟩ := (axes E).exists_remainders (1 : F.Circle).mult (P := P.lines 1 α i) (A := eqn r F P.g' A i) (H := eqn r F P.g D i)
    (H' := eqn r F P.g' D' i) monic_eqn monic_eqn monic_eqn monic_eqn (P.d i) (P.d' i)
  have a := key _ 1 (Ideal.mul_mem_right _ _ (P.margin h i))
  have b := key 1 (eqn r F P.g' B i) (Ideal.mem_of_dvd _ ((_root_.map_dvd _ (eqn_dvd l)).mul_left _) (Ideal.subset_span (.inr rfl)))
  rw [mul_one] at a b
  exact (finrank_le_of_le_sup (sup_le ((tens_mono (multiples_mono eqn_mul_dvd le_rfl) le_rfl).trans a)
    ((tens_mono le_rfl (multiples_mono eqn_mul_dvd le_rfl)).trans b))).trans (Nat.add_le_add_right z _)

include P in
theorem compatible : (F.lift T).Compatible 0 (.range F.ofShift) (F.lift T') := fun ψ => by
  obtain ⟨π, n, c⟩ := P.exists_cuts ψ
  refine ⟨(F.lift T).D (F.lift T') ψ, fun D D' (l : _ < T.width) (l' : _ < T'.width) => ?_⟩
  obtain ⟨a, -, b⟩ := c.D_inf (F.toDiv D) (F.toDiv D')
  rw [inf_comm] at a b
  refine ⟨fun {A B} h => by simpa [Frame.box] using a A B h, ?_, fun {B A} s u u' v m => ?_⟩
  · simp only [Frame.sub_K, add_zero, lift_apply_K, excess_eq_rank_sub_rank_inf₂, b, Frame.sub_unit, lift_apply_unit, Frame.sub_width, lift_apply_width, zero_mul]
    rw [(Frames.indep_K P.disjoint ..).rk_inf, T.rk_K_of_le (by simp [l.le]), T'.rk_K_of_le (by simp [l'.le]), mul_mul_mul_comm, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos T.unit_pos T'.unit_pos).le
    have := ψ.mass_nonneg
    simp only [mass_toDiv, max_def]; split_ifs <;> nlinarith
  obtain ⟨α, rfl⟩ : ∃ α, ψ = extend 1 α := ⟨slice ψ 1, Divisor.ext fun g => by
    obtain ⟨c, f, rfl⟩ := exists_affine g
    rw [extend_apply]; split_ifs with h
    · simp [h]
    by_contra n
    obtain ⟨g, e⟩ := s (subset_tsupport _ n)
    exact h (congrArg F.multiplier e).symm⟩
  have := P.excess_box_le (α := α) (A := F.toDiv A) (B := F.toDiv B) (D := F.toDiv D) (D' := F.toDiv D') v <| shift.surjective.forall.2 fun c x p q => by
    simpa using (m (F.affine (c, 1)) x (by simpa) q).trans (min_le_left ..)
  have z : A.mass ≤ T.width - D.mass + (T'.width - D'.mass) := by
    linarith [Divisor.mass_mono v, show B.mass < T.width - D.mass from u]
  simpa [lift_D, Frame.box, l.le, l'.le, z] using this

end Pair
end Maass.Line.Diagonals
