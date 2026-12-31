import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Jets

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound Matrix
open Free (act act_act)

local notation "I" => ℕ × ℕ × ℕ

variable {F P : Type} [OpField F] [Divisors P] {d k l : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {a b : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {𝒪 : Order Y.C F} (A : T.Sited L 𝒪 a k) (B : T.Sited L 𝒪 b l) {s t : I → Y.Ring} {x q p : Up F} {D n ε : ℝ}

theorem norm_sec_le (c : IsConvex (b - a).1) (f : T.IsFree a b s) (g : T.IsFree a b t) (h : S.Mirrors D x q p) (z : 0 ≤ D) (big : D ≤ n) (pos : 0 ≤ ε)
    (small : ∀ y ∈ Y.wideSec ↑(b + T.deg (n, n) - (a + T.deg (n - D, n - D))), y = Y.seq s * up T.ι p - Y.seq t * up T.ι q →
      Rk (act L (a + T.deg (n - D, n - D)) (b + T.deg (n, n)) y).range ⊥ ≤ .ofReal ε) {e} (m : e ∈ A.base) (i) :
    ‖(sec A B s *ᵥ A.G e) i * x - (sec A B t *ᵥ A.G e) i‖ * n ^ 2 + ‖q‖ * (n - D) ^ 2 ≤ n ^ 2 + ε := by
  obtain ⟨ξ, good, rfl⟩ := (A.mem m).1
  have sum : ((D, D) + (n - D, n - D) : ℝ × ℝ) = (n, n) := by simp
  rw [sec_eq _ _ f, sec_eq _ _ g, mat_G, mat_G, ← area_diag (z.trans big), ← area_diag (sub_nonneg.2 big)]
  generalize (n - D, n - D) = v at *; rw [← sum] at small ⊢
  have low {q} (h : S.IsPoly (D, D) q) := wideSec_mono (T.step (a := a) (add_comm v (D, D)).le) (T.poly_mem ⟨z, z⟩ h)
  have high {s} (f : T.IsFree a b s) : Y.seq s ∈ Y.wideSec ↑(b + T.deg ((D, D) + v) - (a + T.deg ((D, D) + v))) := by rw [add_sub_add_right_eq_sub]; exact Free.seq_mem f.mem c
  have val {s q y} (f : T.IsFree a b s) (h : S.IsPoly (D, D) q) (m : y ∈ S.O v) :
      ((T.plain good).map (f.maps M)).ψ L ((D, D) + v) (S.Θ (q • y)) = act L _ _ (Y.seq s * up T.ι q) (T.π L ξ (a + T.deg v) y) := by
    refine (Letter.val_ψ L _ (S.Θ_mem (h.mem m))).trans ((Maps.lim_trans ..).trans ((Maps.lim_ofSeq L _ _ (Free.seq_mem f.mem c) _).trans (.trans (congrArg _ ?_) (act_act L (low h) (high f) _))))
    rw [S.Θ_Θ (h.mem m)]; exact (Maps.lim_id ..).trans (T.π_act L good (T.poly_mem ⟨z, z⟩ h) (add_comm ..).le m (h.mem m))
  have den := Y.wide.mul_mem_sub (low h.den) (high g)
  have diff := sub_mem (Y.wide.mul_mem_sub (low h.num) (high f)) den
  refine S.norm_le h.den (act L _ _ _ ∘ₗ ⟨⟨fun y : S.O v => T.π L ξ _ y, fun x y => T.π_add L good x.2 y.2⟩, fun c y => T.π_smul L good y.2 c.unop⟩) (fun y e => ?_) pos
    ((Rk.mono_left (LinearMap.range_comp_le_range ..)).trans (small _ diff rfl))
  have := congrFun (B.coords.obeys.eq_zero (T.isRow L b) (v := (D, D) + v) (e := ![(T.plain good).map (f.maps M), (T.plain good).map (g.maps M)])
    (x := ![S.Θ (p • y.1), -S.Θ (q • y.1)]) (Fin.forall_fin_two.2 ⟨fun _ => S.Θ_mem (h.num.mem y.2), fun _ => Submodule.neg_mem _ (S.Θ_mem (h.den.mem y.2))⟩) ?_) i
  · simpa [lin_apply, h.eq y.2, mul_smul, sub_smul, ← sub_eq_add_neg] using this
  rw [Letters.sum_apply, Fin.sum_univ_two]
  refine (congrArg _ (LinearMap.map_neg ..)).trans (add_neg_eq_zero.2 ((val f h.num y.2).trans (.trans ?_ (val g h.den y.2).symm)))
  have := act_sum L (s := ![_, _]) (Fin.forall_fin_two.2 ⟨diff, den⟩) (T.π L ξ _ y)
  simp only [Fin.sum_univ_two, cons_val, sub_add_cancel] at this
  exact this.trans (add_eq_right.2 e)

omit [Serves Y.C F] in
theorem error_spec (f : T.IsFree a b s) (g : T.IsFree a b t) (o : Lies T.reservedᶜ x) : letI Z := op x • sec A B s - sec A B t
    Z * A.one = Z ∧ ∀ e ∈ A.base, ∀ i, (Z *ᵥ A.G e) i = (sec A B s *ᵥ A.G e) i * x - (sec A B t *ᵥ A.G e) i := by
  have comm {y : Up F} (l : Lies T.reserved y) := (Apart.commute ⟨_, l, o⟩).eq
  refine ⟨?_, fun e m i => by simp [mulVec, dotProduct, sub_mul, Finset.sum_mul, mul_assoc, comm ((A.lies_G m).apply _)]⟩
  rw [Matrix.sub_mul, show op x • sec A B s * A.one = op x • (sec A B s * A.one) by
    ext; simp [mul_apply, Finset.sum_mul, mul_assoc, comm ((emb _ (Up F)).lies_iff.2 (A.lies_P ..))], sec_eq _ _ f, sec_eq _ _ g, mat_one, mat_one]

theorem sec_mirrored (c : IsConvex (b - a).1) (f : T.IsFree a b s) (g : T.IsFree a b t) (h : S.IsMirrored x) (o : Lies T.reservedᶜ x) (e : Y.seq s * up T.ι x = Y.seq t) :
    op x • sec A B s = sec A B t := by
  obtain ⟨one, val⟩ := error_spec A B f g o
  refine sub_eq_zero.1 (one.symm.trans ((A.ext fun y m => funext fun i => ?_).trans (Matrix.zero_mul _)))
  rw [val y m, zero_mulVec]
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ρ p => ?_)
  obtain ⟨D, q, h, large⟩ := h ρ p
  obtain ⟨D, l, z⟩ := exists_ge_ge D 0
  refine (sub_le_sub_iff_left 1).1 (large.trans (le_of_shift (D := D) ((eventually_ge_atTop D).mono fun n big => ?_)))
  have := norm_sec_le A B c f g ⟨h.1.mono ⟨l, l⟩, h.2.mono ⟨l, l⟩, h.3⟩ z big le_rfl (fun y _ k => by
    rw [k, map_mul, ← mul_assoc, e, sub_self, show act L _ _ 0 = 0 from LinearMap.ext fun x => by simpa using act_sum L (α := Empty) (b := b + T.deg (n, n)) (s := 0) nofun x]; simp) m i
  linarith

variable (L) in
def _root_.FormsAsCovers.Summit.Prime.Yoneda.IsContinuous (a : Deg H) : Prop :=
  ∀ ⦃b : Deg H⦄, IsConvex (b - a).1 → ∀ ε > 0, ∃ η > 0, ∀ y ∈ Y.wideSec ↑(b - a), ‖y‖ ≤ η → Rk (act L a b y).range ⊥ ≤ .ofReal ε

theorem exists_sec_le (c : IsConvex (b - a).1) (cont : ∀ v ≥ 0, IsContinuous L (a + T.deg v)) (p : 0 < ε) : ∃ ρ > 0, ∀ D, ∃ η > 0, ∀ ⦃x s t⦄, T.IsFree a b s → T.IsFree a b t →
    S.IsNear D ρ η x → Lies T.reservedᶜ x → ‖Y.seq s * up T.ι x - Y.seq t‖ ≤ η → Mx.rk (op x • sec A B s - sec A B t) ≤ ε := by
  obtain ⟨r, e, base, -, frac⟩ := A.narrow one_pos (half_pos p)
  obtain ⟨ρ, pos, few⟩ := exists_pos_mul_lt (half_pos p) (l * r * 4)
  refine ⟨ρ, pos, fun C => ?_⟩
  obtain ⟨D, le, z⟩ := exists_ge_ge C 0
  obtain ⟨n, big, shift⟩ := ((eventually_gt_atTop D).and ((tendsto_shift (1 - ρ) D).eventually_const_le (sub_lt_self _ pos))).exists
  have n0 := pow_pos (z.trans_lt big) 2
  obtain ⟨η, q, small⟩ := cont (n - D, n - D) ⟨sub_nonneg.2 big.le, sub_nonneg.2 big.le⟩ (b := b + T.deg (n, n)) (by
    rw [add_sub_add_comm, ← map_sub]; exact c.add (T.isConvex (by simpa [Prod.le_def]))) _ (mul_pos pos n0)
  refine ⟨min (η / 2) ρ, by positivity, fun x s t f g ⟨y, q, p, h, large, near, ratio⟩ o eq => ?_⟩
  rw [le_min_iff] at near ratio eq; rw [le_div_iff₀ n0] at shift
  obtain ⟨one, val⟩ := error_spec A B f g o
  refine (congrArg Mx.rk one).ge.trans ((frac.mul _).rk_le.trans ?_)
  have each (i j) : rkOf (((op x • sec A B s - sec A B t) * mx A.G e) i j) ≤ 4 * ρ := by
    have k := norm_sec_le A B c f g ⟨h.1.mono ⟨le, le⟩, h.2.mono ⟨le, le⟩, h.3⟩ z big.le (mul_pos pos n0).le (fun w m k => small w m <| by
      rw [k, show Y.seq s * up T.ι p - Y.seq t * up T.ι q = (Y.seq s * up T.ι x - Y.seq t) * up T.ι q - Y.seq s * up T.ι (x * q - p) by rw [map_sub, map_mul]; noncomm_ring]
      grw [norm_sub_le, Laurent.rank_mul_le_left, Laurent.rank_mul_le_right, OpHom.rank_map, eq.1, ratio.1, add_halves]) (base j) i
    refine (congrArg norm (val _ (base j) i)).trans_le ?_
    grw [norm_sub_le_norm_sub_add_norm_sub _ ((sec A B s *ᵥ A.G (e j)) i * y), ← mul_sub, Laurent.rank_mul_le_right, near.2]
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right large (sq_nonneg (n - D))]) n0
  grw [Mx.rk_le_sum, Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j]; simp; linarith

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
