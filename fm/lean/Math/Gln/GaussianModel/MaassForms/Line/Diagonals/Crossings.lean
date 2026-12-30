import Gln.GaussianModel.MaassForms.Line.Diagonals.LineIsCurve
import Gln.GaussianModel.MaassForms.Descent.Separation.Defs

namespace Maass.Line.Diagonals
open GaussianFoundations Adic Adelic Filter Topology Polynomial Quadratic Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' X : Frame k (Shift ℓ) (Plane ℓ)} {f : F.Circle} {φ φ' : Profile (Shift ℓ)}

theorem D_inf_D {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {T T' : Frame k G P} {ψ φ : Profile G} (d : Disjoint T.sites T'.sites)
    (h : ∀ᶠ x in far G P, Disjoint (ψ.about x) (φ.about x)) (w : T.width ≤ ψ.mass + φ.mass) : T.D T' ψ ⊓ T.D T' φ = ⊥ := by
  have l := (inf_le_left (b := T.D T' φ)).trans (T.D_le T' ψ)
  suffices h : Frames.Boxed T T' (ψ + φ) (T.D T' ψ ⊓ T.D T' φ) from
    rk_eq_zero.1 (le_antisymm (by simpa [w] using h.rk_le (Frames.boxed_zero (l.trans (inf_comm ..).le)) d) (rk_nonneg _))
  refine fun δ p => Eventually.frequently ?_
  filter_upwards [ψ.thin_isBox (P := P) (half_pos p), φ.thin_isBox (P := P) (half_pos p)] with β a b ε e
  refine h.frequently.mono fun x h => (excess_eq_zero₂.2 ?_).trans_le e.le
  have q (Q : k.Sub Unit) : Q.pow Unit = Q := by ext x; simp [Unique.forall_iff]
  have s : (ψ + φ).lower δ ≤ ψ.lower (δ / 2) + φ.lower (δ / 2) := fun g => by simp only [Divisor.lower_apply, Divisor.add_apply]; grind
  have t (ψ : Profile G) : (ψ.lower (δ / 2)).about x ≤ ψ.about x := Divisor.about_mono (fun _ => by simp) x
  rw [T.box_eq T' d]; refine le_inf ?_ l
  grw [T.D_le_box T' (a x), T.D_le_box T' (b x), Frames.box_le_sup, Frames.box_le_sup, ← T.K_anti (Divisor.about_mono s x)]
  rw [Divisor.about_add, T.K_add (h.mono (t ψ) (t φ)), ← q (T'.K _), inf_sup_pow (Frames.indep_K d ..) (Frames.indep_K d ..)]

theorem exists_above (α : Profile (Shift ℓ)) (θ : Plane ℓ → Plane ℓ → Plane ℓ) (c : Continuous θ.uncurry) :
    ∃ β : Profile (Shift ℓ), ∀ u v, 0 < α (shift u) → 0 < α (shift v) → α (shift u) + α (shift v) ≤ β (shift (θ u v)) := by
  have s := α.hasCompactSupport.comp_homeomorph shift
  obtain ⟨β, h, -⟩ := exists_profile ((s.isCompact.prod s).image (shift.continuous.comp c)) isOpen_univ (Set.subset_univ _)
  obtain ⟨b, l⟩ := α.exists_apply_le
  refine ⟨(b + b) • β, fun u v p q => ?_⟩
  grw [Divisor.smul_apply, h (shift (θ u v)) ⟨(u, v), ⟨subset_tsupport _ p.ne', subset_tsupport _ q.ne'⟩, rfl⟩, l, l]; simp

theorem eventually_disjoint (n : f ≠ 1) (φ φ' : Profile (Shift ℓ)) :
    ∀ᶠ x in far F.Affine (Plane ℓ), Disjoint ((extend (1 : F.Circle) φ).about x) ((extend f φ').about x) := by
  obtain ⟨γ, -, -, -, -, e, -⟩ := Circle.exists_crossing n
  rw [far_affine, far_plane]
  filter_upwards [(((φ.hasCompactSupport.comp_homeomorph shift).isCompact.prod (φ'.hasCompactSupport.comp_homeomorph shift)).image
    (f := fun p => rationalAdelicGL (ℓ := ℓ) γ • (p.2 - p.1)) (by fun_prop)).compl_mem_cocompact] with x h
  simp only [Divisor.disjoint_def, about_extend_apply]
  by_contra! ⟨y, a, b⟩
  exact h ⟨(_, _), ⟨subset_tsupport _ a, subset_tsupport _ b⟩, by simp only [one_smul, sub_sub_sub_cancel_left, e]⟩

theorem exists_crossings (n : f ≠ 1) (φ : Profile (Shift ℓ)) : ∃ (e : ℕ) (S : Div ℓ), ∀ c : Plane ℓ, ∃ g : Shift ℓ, ∀ r N,
    aeval (ζ' E) (F.zeros (orders (r + e) N (g • S))) ∈ Ideal.span {aeval (ζ E - (1 : F.Circle).mult • ζ' E) (F.zeros (orders r N (φ.about 0))),
      aeval (ζ E - f.mult • ζ' E) (F.zeros (orders r N ((shift c • φ).about (0 : Plane ℓ))))} := by
  obtain ⟨γ, e, -, i, -, -, l⟩ := Circle.exists_crossing n
  obtain ⟨S, s⟩ := exists_above φ (fun u v => rationalAdelicGL (ℓ := ℓ) γ • (v - u)) (by fun_prop)
  have z : 1 - f.mult ≠ 0 := sub_ne_zero.2 (by simpa using Circle.mult_injective.ne n.symm)
  refine ⟨e, S.about 0, fun c => ⟨shift (rationalAdelicGL (ℓ := ℓ) γ • c), fun r N => zeros_mem_span (-(1 - f.mult)⁻¹) (1 - f.mult)⁻¹
    (by rw [map_one]; match_scalars <;> grind) fun a b u v => ⟨γ.1 *ᵥ (b - a), ?_, ?_⟩⟩⟩
  · have := congrArg F.pos (i (b - a))
    rw [map_sub, map_sub, f.pos_smul] at this; grind
  replace u := of_orders_ne_zero u
  replace v := of_orders_ne_zero v
  rw [orders_of_mem ((l ..).2 (sub_mem v.1 u.1))]; apply Nat.le_floor
  grw [Nat.cast_add, orders_le, orders_le, ← add_mul]; gcongr
  rw [shift_smul_apply, addr_mulVec, ← smul_sub, map_sub]
  simp only [about_apply, Divisor.translate_apply, shift_inv, smul_eq_mul, shift_mul, sub_zero] at u v ⊢
  convert s _ _ u.2 v.2 using 4; abel

theorem HasMass.outer (t : Tendsto r σ.𝒰 atTop) (e : ℕ) (S : Div ℓ) :
    HasMass ℓ r (fun i => (Line.orders (r i + e) (σ.N i) S).degree) (ℓ ^ (2 * e : ℤ) * S.mass) :=
  ((tendsto_degree_orders (tendsto_atTop_add_const_right _ (e : ℤ) t) S).const_mul _).congr fun i => by
    have := prime_pos (ℓ := ℓ)
    rw [vol, mul_add, zpow_add₀ this.ne']; field_simp

theorem HasMass.le_of_lt {d d' w w'} (h : HasMass ℓ r d w) (h' : HasMass ℓ r d' w') (l : w < w') : ∀ᶠ i in σ.𝒰, d i ≤ d' i :=
  (Tendsto.eventually_lt h h' l).mono fun i h => Nat.cast_le.1 ((div_lt_div_iff_of_pos_right (vol_pos i)).1 h).le

theorem exists_outer {B W u d} (t : IsTower F 𝒜 B r W u) (h : Tendsto r σ.𝒰 atTop) (x : Reduces F 𝒜 B r 1 d X) (e : ℕ) {S : Div ℓ}
    (l : X.width + ℓ ^ (2 * e : ℤ) * S.mass < W) :
    X.K S ≤ B.red 𝒜 fun i => multiples (F.zeros (orders (r i + e) (σ.N i) S)) (d i + (orders (r i + e) (σ.N i) S).degree) := by
  choose n s using fun i => exists_add_of_le (orders_mono (r := r i) (R := r i + e) (N := σ.N i) (by omega) (le_refl S))
  have b (i) : d i + (F.zeros (n i)).natDegree ≤ d i + (orders (r i + e) (σ.N i) S).degree := by simp [s]
  rw [x.K_eq, ← t.outer (H₁ := fun i => F.zeros (n i))]
  · exact 𝒜.sub_mono _ (.of_forall fun i => Submodule.comap_mono (multiples_mono (by simp [s, F.zeros_add]) (b i)))
  filter_upwards [(HasMass.add x.tendsto (.outer h e S)).eventually_le l] with i l
  refine ⟨.prod fun _ _ => (Splits.X_sub_C _).pow _, fun z o => ?_, by grw [b, l, vol]⟩
  obtain ⟨a, m, o⟩ := Finset.prod_eq_zero_iff.1 ((F.eval_zeros ..).symm.trans o)
  rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero o), F.le_norm_pos]; intro c
  have := DFunLike.congr_fun (s i) a
  rw [Finsupp.add_apply, orders_of_mem c, orders_of_mem (disc_mono (by omega) c)] at this
  exact Finsupp.mem_support_iff.1 m (by omega)

theorem Pair.bezout (P : Pair r F 𝒜 T T') (n : f ≠ 1) {H : σ → E[X]} {d w} (m : HasMass ℓ r d w) (l : T.width + w + φ'.mass < T'.width)
    (u : T.width ≤ φ.mass + φ'.mass) (e : ∀ i, (P.lines 1 φ i).natDegree + (P.lines f φ' i).natDegree ≤ P.d i)
    (h : ∀ i, aeval (ζ' E) (H i) ∈ Ideal.span {aeval (ζ E - (1 : F.Circle).mult • ζ' E) (P.lines 1 φ i), aeval (ζ E - f.mult • ζ' E) (P.lines f φ' i)}) :
    T.K 0 ⊓ (P.B'.red 𝒜 fun i => multiples (H i) (d i)) ≤ (F.lift T).D (F.lift T') (extend 1 φ) ⊔ (F.lift T).D (F.lift T') (extend f φ') := by
  have a := P.cuts_lines 1 φ
  have b := P.cuts_lines f φ'
  have z := D_inf_D (T := F.lift T) (T' := F.lift T') P.disjoint (eventually_disjoint n φ φ') (by simpa)
  replace l := (((P.mass.add m).add (.const P.level 1)).add b.mass).le_of_lt P.mass' (by simpa)
  rw [← a.red_diag, ← b.red_diag] at z ⊢
  rw [← P.red_sup (M := P.diag _) (M' := P.diag _) (fun _ => inf_le_left) (fun _ => inf_le_left) (z.trans_le bot_le), P.left.K_eq]
  refine (P.red_tens (.of_forall fun _ => inf_le_left) (l.mono fun i l => inf_le_left.trans (degreeLT_mono (by omega)))).ge.trans (P.red_mono ?_)
  refine l.mono fun i l => tens_le.2 fun g u p v => ?_
  obtain ⟨q, m, s, t⟩ := (axes E).bezout (Circle.mult_injective.ne n.symm) monic_eqn monic_eqn (tens_le_total (mem_tens u v))
    (Ideal.mem_of_dvd _ ((_root_.map_dvd _ (mem_multiples.1 v).2).mul_left _) (h i))
  replace m : q ∈ P.rect 0 0 i := P.rect_zero i ▸ tens_mono (degreeLT_mono (e i)) (degreeLT_mono l) m
  exact Submodule.mem_sup.2 ⟨_, P.mem_diag.2 ⟨sub_mem (mem_tens u (multiples_mono (by simp) (by omega) v)) m, t⟩, q, P.mem_diag.2 ⟨m, s⟩, sub_add_cancel ..⟩

variable (𝒜) in
theorem crossings (h : IsLevel ℓ σ r) (n : f ≠ 1) (p : 0 < φ.mass) : ∃ (m : ℝ) (S : Plane ℓ → Div ℓ), ∀ s : Finset (Plane ℓ), ∀ w ≥ m,
    ∃ T T' X, AtLevel F 𝒜 r T ∧ AtLevel F 𝒜 r T' ∧ X ≤ T'.K 0 ∧ Disjoint T.sites T'.sites ∧ φ.mass < T.width ∧ T'.width = w ∧
      On T'.sites X ∧ exc (T'.K 0) X ≤ T'.unit * m ∧ ∀ c ∈ s,
        T.K 0 ⊓ (T'.K (S c) ⊓ X) ≤ (F.lift T).D (F.lift T') (extend 1 φ) ⊔ (F.lift T).D (F.lift T') (extend f (shift c • φ)) := by
  obtain ⟨e, S, s⟩ := exists_crossings n φ
  choose g s using s
  have o : 0 ≤ ℓ ^ (2 * e : ℤ) * S.mass := mul_nonneg (by positivity) S.mass_nonneg
  obtain ⟨m, l⟩ := exists_gt (3 * φ.mass + ℓ ^ (2 * e : ℤ) * S.mass)
  refine ⟨m, fun c => g c • S, fun cs _ v => ?_⟩
  obtain ⟨w, z, rfl⟩ := exists_nonneg_add_of_le v
  rw [add_comm m]
  obtain ⟨B', u, t', -⟩ := exists_tower F 𝒜 h (w + m) Set.countable_empty
  obtain ⟨d, a⟩ := HasMass.exists ℓ h.tendsto z
  obtain ⟨d', b⟩ := HasMass.exists ℓ h.tendsto (w := m) (by linarith)
  obtain ⟨T', a', w', rfl⟩ := t'.frame 1 (a.add b) le_rfl
  obtain ⟨X, x, rfl, u⟩ := t'.frame 1 a (by linarith)
  have i := t'.inf x a' (by simp)
  obtain ⟨d₁, b, big⟩ : ∃ n, HasMass ℓ r n (φ.mass + φ.mass) ∧ ∀ c ∈ cs, ∀ i,
      (orders (r i) (σ.N i) (φ.about 0)).degree + (orders (r i) (σ.N i) ((shift c • φ).about 0)).degree ≤ n i := by
    induction cs using Finset.cons_induction with
    | empty => simpa using HasMass.exists ℓ h.tendsto (add_pos p p).le
    | cons c cs _ i =>
      obtain ⟨n, b, l⟩ := i
      have := b.add (((HasMass.orders h.tendsto 1 (φ.about 0)).add (.orders h.tendsto 1 ((shift c • φ).about 0))).sub b)
      simp only [Divisor.mass_about, Divisor.mass_translate, sub_self, max_self, add_zero, Pi.one_apply, one_smul] at this
      exact ⟨_, this, by rw [Finset.forall_mem_cons]; exact ⟨fun _ => le_add_tsub, fun c m i => (l c m i).trans le_self_add⟩⟩
  obtain ⟨B, _, t, s'⟩ := exists_tower F 𝒜 h (φ.mass + φ.mass) T'.countable
  obtain ⟨T, y, w, -⟩ := t.frame 1 b le_rfl
  let P : Pair r F 𝒜 T T' := ⟨y, a', y.sites ▸ s'.symm, h.tendsto, by linarith, by linarith⟩
  have q (f α i) : P.lines f α i = F.zeros (orders (r i) (σ.N i) (α.about 0)) := by simp [P, Pair.lines, eqn, show shift.symm (1 : Shift ℓ) = 0 from rfl]
  refine ⟨T, T', X.K 0, y.atLevel, a'.atLevel, (i 0).trans_le inf_le_right, P.disjoint, by linarith, w', a'.sites ▸ x.sites ▸ X.on_K 0, ?_, fun c m => ?_⟩
  · rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← i, X.rk_K_of_le (by simpa), T'.rk_K_of_le (by rw [Divisor.mass_zero]; linarith), u, w']; linarith
  grw [inf_comm (T'.K _), ← i, exists_outer t' h.tendsto x e (S := g c • S) (by rw [Divisor.mass_translate]; linarith)]
  exact P.bezout n (a.add (.outer h.tendsto e _)) (by simp only [Divisor.mass_translate]; linarith) (by simp [w])
    (fun i => by rw [q, q, F.natDegree_zeros, F.natDegree_zeros]; exact big c m i) fun i => by rw [q, q]; exact s c _ _

theorem sharedCrossings {C : Curve k F.Affine (Plane ℓ)} (h : IsLevel ℓ σ r) (c : ∀ T, AtLevel F 𝒜 r T → F.lift T ∈ C.frames) {x : Plane ℓ} {g : F.Affine}
    (e : g • x = x) (n : g ≠ 1) : Descent.SharedCrossings C g := by
  obtain ⟨a, f, rfl⟩ := exists_affine g
  replace n : f ≠ 1 := by rintro rfl; simp_all
  obtain ⟨α, p⟩ := (thin_mass_pos (G := Shift ℓ)).exists
  choose β b using fun f : F.Circle => exists_above α (fun u v => u - f • v) (by fun_prop)
  have box {f φ} (l : β f ≤ φ) (c) (y : Plane ℓ) :
      IsBox (extend f (shift c • φ)) ((extend 1 α).about (F.affine (c, f) • y)) ((extend 1 α).about y) := fun u v => by
    simp only [about_extend_apply, one_smul, affine_smul, Divisor.translate_apply, shift_inv, smul_eq_mul, shift_mul]
    refine fun p q => ((b f _ _ p q).trans (l _)).trans_eq ?_
    congr 2; rw [smul_sub]; abel
  obtain ⟨m, S, s⟩ := crossings 𝒜 h n (φ := β 1 + β f + α) (p.trans_le (Divisor.mass_mono le_add_self))
  choose v e using show ∀ g, ∃ c, g * F.affine (a, f) * g⁻¹ = F.affine (c, f) from fun g => by obtain ⟨c, f, rfl⟩ := exists_affine g; simp
  classical
  refine ⟨extend 1 α, m, Divisor.mass_pos.1 (by simpa), fun t => ⟨F.toDiv.symm (t.sup (S ∘ v)), (eventually_ge_atTop m).mono fun w l => ?_⟩⟩
  obtain ⟨T, T', X, a, a', x, d, w, w', o, l, s⟩ := s (t.image v) w l
  refine ⟨_, c _ a, _, c _ a', X, x, d, (mass_extend _ α).trans_lt ((Divisor.mass_mono le_add_self).trans_lt w), w', o, l, fun g m =>
    ⟨_, _, fun y => ⟨?_, e g ▸ box (le_add_self.trans le_self_add) _ y⟩, le_trans ?_ (s _ (t.mem_image_of_mem v m))⟩⟩
  · simpa using box (f := 1) (φ := β 1 + β f + α) (le_self_add.trans le_self_add) 0 y
  · exact inf_le_inf_left _ (inf_le_inf_right _ (T'.K_anti (t.le_sup (f := S ∘ v) m)))

end Maass.Line.Diagonals
