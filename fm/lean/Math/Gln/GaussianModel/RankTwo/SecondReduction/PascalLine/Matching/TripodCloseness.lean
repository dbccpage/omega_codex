import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Units.ValueOfGraph
import Gln.GaussianModel.Foundations.Moduli.Tripod.Main
import Gln.GaussianModel.Foundations.Moduli.Tripod.Tangent
import Gln.GaussianModel.Foundations.Lines.Main
import Gln.GaussianModel.MaassForms.Descent.GeneralPosition

namespace RankTwoForms.Integers.Pascal.Matching
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod Lin.Sub Filter

variable {L Ω : Lin} [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {ε q r : ℝ}

variable (L) in
theorem close_value (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] (x : Point L Ω) ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃V : Rough L ι⦄
    ⦃V' : Rough L κ⦄, V.Close δ V' → (V.map (x ·)).Near δ → (V'.map (x ·)).Near δ → (V.map (x ·)).Close ε (V'.map (x ·)) := by
  replace p := inv_pos.2 p; obtain ⟨k, q, l⟩ := exists_width p 1
  refine ⟨_, tolerance_pos₂ p q, fun Ω _ _ x ι κ _ _ V V' h n n' => ?_⟩
  wlog a : V.Apart V' generalizing V'
  · obtain ⟨g, a⟩ := h.left.toValid.exists_apart h.right.toValid
    refine (Rough.close_perm_right (g := g)).1 ?_
    simpa [x.map_perm] using this _ (Rough.close_perm_right.2 h) (by simpa [x.map_perm] using n'.map (perm g)) a
  obtain ⟨G, g⟩ := h.exists_graph a; obtain ⟨S, o, o'⟩ := a
  rw [← inv_inv ε]; generalize ε⁻¹ = T at *
  have u : Cut S V T k := ⟨p, q, o, h.left⟩; have v : Cut Sᶜ V' T k := ⟨p, q, o', h.right⟩
  have u' : Cut S (V.map (x ·)) T k := ⟨p, q, o.map fun _ => x.on, n⟩
  have v' : Cut Sᶜ (V'.map (x ·)) T k := ⟨p, q, o'.map fun _ => x.on, n'⟩
  have sum {y : L.Sub ι} {z : L.Sub κ} (a : On S y) (b : On Sᶜ z) : x (y.left κ ⊔ z.right ι) = (x y).left κ ⊔ (x z).right ι :=
    x.map_left_sup_right (On.indep_compl a b)
  have null : (V.map (x ·)).null (V'.map (x ·)) = x (V.null V') := (sum o.1 o'.1).symm
  let f (X : (u.prod v).Sub) := u'.ind v' (x X.1)
  have mono : Monotone f := fun _ _ l => inf_le_inf_right (α := Ω.Sub _) _ (sup_le_sup_right (x.mono l) _)
  have e (X) : (f X).1 = x X.1 := by
    change (_ ⊔ _) ⊓ _ = _
    rw [sup_eq_left.2 (null.trans_le (x.mono X.3)), inf_eq_left]
    refine (x.mono (X.4.trans (tens_sup_null (u.near.le_A T) (v.near.le_A T)).le)).trans ((x.inf_le ..).trans ?_)
    exact (inf_le_inf (sum (o.2 T).1 o'.1).le (sum o.1 (o'.2 T).1).le).trans (tens_sup_null (n.le_A T) (n'.le_A T)).ge
  have key {y z} {a : u.toRankedSubquotient.Sub} {b : v.toRankedSubquotient.Sub} {a' : u'.toRankedSubquotient.Sub} {b' : v'.toRankedSubquotient.Sub} (i : On S y) (j : On Sᶜ z) (s : a.1 ≤ y) (t : b.1 ≤ z)
      (s' : a'.1 = x (V.A T) ⊓ x y) (t' : b'.1 = x (V'.A T) ⊓ x z) : f ((u.plane v).l a ⊔ (u.plane v).r b) ≤ (u'.plane v').l a' ⊔ (u'.plane v').r b' := by
    have : V.null V' ≤ y.left κ ⊔ z.right ι := sup_le_sup (left_mono (a.3.trans s)) (right_mono (b.3.trans t))
    exact u'.ind_le v' (x.on i) (x.on j) s' t' <| (x.mono (sup_le (sup_le (le_sup_of_le_left (inf_le_left.trans (left_mono s))) this)
      (sup_le (le_sup_of_le_right (inf_le_right.trans (right_mono t))) this))).trans (sum i j).le
  refine u'.close v' (G := fun c => f (u.ind v (G (T * c))))
    (fun _ _ l => mono (inf_le_inf_right (α := L.Sub _) _ (sup_le_sup_right (g.1 (by gcongr)) _))) (fun c m t m' => .mono (e := (k : ℝ)⁻¹ ^ 2) ?_ ?_) l
  · exact (Units.isStep_value (u.isStep v g (grid_mem m)) mono (fun X => by change (rk (f X).1 - rk (Rough.null ..)) / _ = _; rw [e, null, x.rk_eq, x.rk_eq]; rfl)
      (fun _ _ => key (o.2 _).1 (o'.2 _).1 inf_le_right inf_le_right rfl rfl) (fun _ _ => key (o.2 _).2.1 (o'.2 _).2.1 inf_le_right inf_le_right rfl rfl)
      fun _ _ => key (o.2 _).2.2 (o'.2 _).2.2 inf_le_right inf_le_right rfl rfl).fits (grid_mem m')
  · simpa using Leg.sq_le (n := k)

theorem close_embed (F : SubField L) (p : 0 < ε) : ∃ δ > 0, ∀ (σ : PartialFieldEmb F L) ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃V : Rough L ι⦄ ⦃V' : Rough L κ⦄,
    V.In F.toClass → V'.In F.toClass → V.Close δ V' → (V.map (σ ·)).Close ε (V'.map (σ ·)) := by
  obtain ⟨δ, d, H⟩ := descends p
  have lift {ι : Type} [Finite ι] {V : Rough L ι} (m : V.In F.toClass) : ∃ U : Rough _ ι, U.map (F.incl ·) = V := by
    have : ∀ X : L.Sub ι, F X → ∃ Y, F.incl Y = X := fun _ => F.exists_incl
    choose! f e using this
    exact ⟨V.map f, m.map_congr (g := id) e⟩
  refine ⟨δ, d, fun σ ι κ _ _ V V' m m' h => ?_⟩
  obtain ⟨V, rfl⟩ := lift m; obtain ⟨V', rfl⟩ := lift m'
  simpa using (H F.incl h).map σ.toSitedFieldEmbedding

omit [Complete L] [Complete Ω] in
theorem hasPackings_of (k : (⊤ : SubField L).HasPackings) (j : SitedFieldEmbedding L Ω) : (⊤ : SubField Ω).HasPackings := fun ι _ _ =>
  let ⟨Φ, h, _⟩ := k ι; ⟨j Φ, Maass.Descent.GeneralPosition.General.isPacking_map (j.toPartialRankEmbedding ⊤).toPHom trivial h, trivial⟩

variable {ι κ μ : ℕ → Type} [∀ n, Finite (ι n)] [∀ n, Finite (κ n)] [∀ n, Finite (μ n)]

structure Similar (q : ℝ) (U : ∀ n, Rough Ω (ι n)) (V : ∀ n, Rough Ω (κ n)) : Prop where
  pos : 0 < q
  left : Same atTop atTop U U
  right : Same atTop atTop V V
  same : Same atTop atTop U fun n => (V n).rescale q

namespace Similar
variable {U : ∀ n, Rough Ω (ι n)} {V : ∀ n, Rough Ω (κ n)} {W : ∀ n, Rough Ω (μ n)} (k : (⊤ : SubField Ω).HasPackings)
include k

theorem trans (h : Similar q U V) (h' : Similar r V W) : Similar (r * q) U W := ⟨mul_pos h'.1 h.1, h.2, h'.3,
  .trans k h.2 (h.3.rescale h.1) (h'.3.rescale (mul_pos h'.1 h.1)) h.4 (by simpa using h'.4.rescale h.1)⟩

theorem exists_of_char {p : ℕ} (prime : p.Prime) (u : Similar p U U) (v : Similar p V V) : ∃ q, Similar q U V := by
  obtain ⟨Ω₁, _, _, j, A, a, -, f⟩ := HasLimits.out atTop U k u.2
  obtain ⟨Ω₂, _, _, j', B, b, -, g⟩ := Tripod.HasLimits.out atTop (fun n => (V n).map (j ·)) (hasPackings_of k j) ((Same.map_iff j).2 v.2)
  have := ((Lines.Theory.out Ω₁).isLine_map j').2 a
  let J := j'.comp j
  have k := hasPackings_of k J
  have f : Same atTop atTop (fun n => (U n).map (J ·)) (truncate (A.map j')) := .of_frequently k ((Same.map_iff J).2 u.2) (cauchy_truncate _) fun ε e =>
    fun h => let ⟨_, f, h⟩ := ((f ε e).and (eventually_swap_iff.1 h).curry).exists; let ⟨_, f, h⟩ := (f.and h).exists; h (by dsimp only; rw [Truncations.map]; exact f.map j')
  have g : Same atTop atTop (fun n => (V n).map (J ·)) (truncate B) := .of_frequently k ((Same.map_iff J).2 v.2) (cauchy_truncate _) fun ε e =>
    fun h => let ⟨_, f, h⟩ := ((g ε e).and (eventually_swap_iff.1 h).curry).exists; let ⟨_, f, h⟩ := (f.and h).exists; h f
  have key {ι κ : ℕ → Type} [∀ n, Finite (ι n)] [∀ n, Finite (κ n)] {U : ∀ n, Rough Ω (ι n)} {V : ∀ n, Rough Ω (κ n)} {A B : Lines.Flags Ω₂} [A.IsLine] [B.IsLine]
      (u : Same atTop atTop U U) (v : Same atTop atTop V V) (a : Same atTop atTop (fun n => (U n).map (J ·)) (truncate A))
      (b : Same atTop atTop (fun n => (V n).map (J ·)) (truncate B)) {q} (p : 0 < q) : (Same atTop atTop U fun n => (V n).rescale q) ↔ A.HasGraph (B.rescale q) := by
    have u := (Same.map_iff J).2 u; have v := ((Same.map_iff J).2 v).rescale p; have s := cauchy_truncate A; have t := (cauchy_truncate B).rescale p
    rw [hasGraph_rescale_iff p, ← Same.map_iff J]
    exact ⟨fun h => .trans k s u t a.symm (.trans k u v t h (b.rescale p)), fun h => Same.trans k u s v a (.trans k s t v h (b.rescale p).symm)⟩
  obtain ⟨q, pos, h⟩ := (Lines.Theory.out Ω₂).same ⟨prime, (key u.2 u.2 f f u.1).1 u.4⟩ ⟨prime, (key v.2 v.2 g g v.1).1 v.4⟩
  exact ⟨q, pos, u.2, v.2, (key u.2 v.2 f g pos).2 h⟩

end Similar

theorem close_of_similar (e : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃ι κ : ℕ → Type⦄ [∀ n, Finite (ι n)] [∀ n, Finite (κ n)]
    ⦃U : ∀ n, Rough Ω (ι n)⦄ ⦃V : ∀ n, Rough Ω (κ n)⦄ (n), (⊤ : SubField Ω).HasPackings → Similar 1 U V →
      (∀ m ≥ n, (U n).Close δ (U m) ∧ (V n).Close δ (V m)) → (U n).Close ε (V n) := by
  obtain ⟨η, p, H⟩ := Moduli.Transitive.out ε e; obtain ⟨δ, q, H'⟩ := Moduli.Transitive.out η p
  have d := lt_min p q
  refine ⟨_, d, fun Ω _ _ ι κ _ _ U V n k s h => ?_⟩
  obtain ⟨m, l, u, v, c⟩ := ((eventually_ge_atTop n).and ((s.2.self q).and ((s.3.self d).and (s.4 δ q).diag_of_prod))).exists
  exact H _ _ _ _ _ (V m) _ k ((h n le_rfl).1.mono d (by simp)) (v.mono d (by simp)) ((h n le_rfl).2.mono d (by simp))
    (H' _ _ _ _ _ (U m) _ k ((h n le_rfl).1.mono d (by simp)) u (v.mono d (by simp)) ((h m l).1.mono d (by simp)) (by simpa using c)) ((h m l).2.symm.mono d (by simp))

end RankTwoForms.Integers.Pascal.Matching
