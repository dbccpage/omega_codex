import Gln.GaussianModel.Ramanujan.Averaging.Edge.GradedExtension
import Gln.GaussianModel.Ramanujan.Averaging.Edge.FractionAction

noncomputable section
namespace RamanujanBound.Average.Edge
open CategoryTheory Limits Variety Filter

variable {k : Type} [Field k] {X : Variety k} {s : ℕ} {L : Fin s → X.System (Fin 2)} {I : Ideal X.A} {i : Fin s} (M : Model L I i)
  {K : Type} [Field K] {C : Type*} [Category C] [Abelian C] [Linear K C] {J J' : GrMod X.deg C}

variable (J J') in
abbrev both : GrMod X.deg C where
  obj b := J.obj b ⊞ J'.obj b
  act a b := .mk' (fun x => biprod.map (J.act a b x) (J'.act a b x)) fun x y => biprod.hom_ext _ _ (by simp) (by simp)
  act_of_ne hx h := biprod.hom_ext _ _ (by simp [J.act_of_ne hx h]) (by simp [J'.act_of_ne hx h])
  act_one a := biprod.hom_ext _ _ (by simp) (by simp)
  act_mul c y hx h := biprod.hom_ext _ _ (by simp [J.act_mul c y hx h]) (by simp [J'.act_mul c y hx h])

theorem isIso_both {a b x} (_ : IsIso (J.act a b x)) (_ : IsIso (J'.act a b x)) : IsIso ((both J J').act a b x) :=
  (biprod.mapIso (asIso (J.act a b x)) (asIso (J'.act a b x))).isIso_hom

theorem onRoots_both {l} {q : Polynomial K} (h : OnRoots l q J) (h' : OnRoots l q J') : OnRoots l q (both J J') := fun b => by
  obtain ⟨i, t, c, z⟩ := h b
  obtain ⟨i', t', c', z'⟩ := h' b
  unfold IsCoord at c c'
  refine ⟨isIso_both i i', biprod.map t t', biprod.hom_ext _ _ (by simp [c]) (by simp [c']), biprod.hom_ext _ 0 ?_ ?_⟩
  · rw [aeval_comm (biprod.map_fst t t'), z, zero_comp]; exact comp_zero
  · rw [aeval_comm (biprod.map_snd t t'), z', zero_comp]; exact comp_zero

def Model.Spans {N : Type} {b : X.G} (f : N → Frac L I b) (v : M.R) (g : X.G) : Prop :=
  loc M.F M.ι (M.curve.A ⊔ M.curve.B) g ≤ loc M.F M.ι M.curve.A g ⊔ loc M.F M.ι M.curve.B g ∧
  ∃ r : N → M.R, Submodule.span M.F (.range r) = loc M.F M.ι M.curve.A g ⊓ loc M.F M.ι M.curve.B g ∧
    ∀ n, M.ι (f n).den * (v * r n) = M.ι (f n).num

theorem Model.exists_frac {b : X.G} {r : M.R} (h : r ∈ loc M.F M.ι M.curve.A (-b)) : ∃ f : Frac L I b, M.ι f.den * r = M.ι f.num :=
  let ⟨a, u, x, m, e⟩ := M.fibre.exists_num (M.loc_le h)
  ⟨⟨a.deg, x, a.val, neg_add_eq_sub b _ ▸ m, a.mem, u⟩, e⟩

theorem eventually_span {F R : Type} [Field F] [AddCommGroup R] [Module F R] {P : Submodule F R} (h : P.FG) :
    ∀ᶠ n in atTop, ∃ r : Fin n → R, Submodule.span F (.range r) = P :=
  let ⟨n, h⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
  eventually_atTop.2 ⟨n, Nat.le_induction h fun _ _ ⟨r, e⟩ => ⟨Fin.cons 0 r, by simpa⟩⟩

theorem Model.exists_twist (S : Finset X.G) : ∃ (e : X.G) (v : M.R) (n : ℕ), ∀ b, ∃ f : Fin (n + 1) → Frac L I b,
    UnitOn L I (f 0).num ∧ (b ∈ S → M.Spans f v (e - b)) := by
  obtain ⟨l, hl⟩ := (S.eventually_all.2 fun b _ => (M.curve.vanish_one (-b)).and (M.ample (-b))).exists
  simp only [neg_add_eq_sub] at hl
  obtain ⟨n, hn⟩ := (S.eventually_all.2 fun b _ => eventually_span (M.curve.finite_zero (l • M.curve.a.deg - b))).exists
  have unit (l : ℕ) : IsUnit (M.ι (M.curve.a ^ l).val) := by simpa using M.curve.unit_a.pow l
  obtain ⟨v, hv, m⟩ := exists_inv (F := M.F) (unit l)
  refine ⟨l • M.curve.a.deg, v, n, fun b => ?_⟩
  by_cases hb : b ∈ S
  · obtain ⟨van, x, hx, u⟩ := hl b hb
    obtain ⟨r, hr⟩ := hn b hb
    have e : Submodule.span M.F (.range (Fin.cons (M.ι x) r)) = Submodule.span M.F (.range r) := by
      rw [Fin.range_cons]; exact Submodule.span_insert_eq_span (hr.ge ⟨mem_loc hx, mem_loc hx⟩)
    choose f hf using fun a => M.exists_frac (b := b) (loc_mul (loc_mono (N := M.curve.A) (Submonoid.powers_le.2 ⟨l, rfl⟩) m)
      ((e.trans hr).le (Submodule.subset_span ⟨a, rfl⟩)).1 (by rw [Form.deg_pow]; abel))
    exact ⟨f, M.fibre.unitOn (hf 0 ▸ (M.fibre.unit (a := ⟨_, _, (f 0).den_mem⟩) (f 0).unit).mul
      ((IsUnit.of_mul_eq_one_right _ hv).mul (M.fibre.unit (a := ⟨_, x, hx⟩) u))), fun _ => ⟨van, _, e.trans hr, hf⟩⟩
  · obtain ⟨l, x, hx, u⟩ := (M.ample (-b)).exists
    exact ⟨fun _ => ⟨_, x, _, neg_add_eq_sub b _ ▸ hx, (M.curve.a ^ l).mem, M.fibre.unitOn (unit l)⟩, u, (absurd · hb)⟩

theorem Model.exists_link [Algebra k K] [X.Homog I] (e : X.G) (v : M.R) (hJ : IsJets L I J) (hJ' : IsJets L I J') (h : Scalar K J) (h' : Scalar K J')
    (φ : J.obj 0 ⟶ J'.obj 0) (hφ : ∀ j ≠ i, ∀ t t', IsCoord (L j) J t → IsCoord (L j) J' t' → t ≫ φ = φ ≫ t') :
    ∃ (W : GrMod X.deg C) (p : W ⟶ J) (p' : W ⟶ J'), (∀ g, Mono (W.act g (M.curve.a.deg + g) M.curve.a.val)) ∧
      (∀ g, IsPullback (W.act g (M.curve.a.deg + g) M.curve.a.val) (W.act g (M.curve.a.deg + g) M.curve.b.val)
        (W.act _ (M.curve.a.deg + (M.curve.a.deg + g)) M.curve.b.val) (W.act _ _ M.curve.a.val)) ∧
      Scalar K W ∧ (∀ a b, ∀ x ∈ I, W.act a b x = 0) ∧ (∀ j ≠ i, ∀ q : Polynomial K, OnRoots (L j) q J → OnRoots (L j) q J' → OnRoots (L j) q W) ∧
      ∀ {N b} (f : N → Frac L I b), M.Spans f v (e - b) →
        IsRelation (p.app b) (p'.app b) (fun a => hJ.frac (f a) ≫ φ) fun a => hJ'.frac (f a) := by
  let _ : Acts M.F (J'.obj 0) := ⟨M.θ hJ'⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ∀ b, M.R →ₗ[M.F] ((both J J').obj b ⟶ J'.obj 0),
      ∀ b r, ρ b r = biprod.fst ≫ M.fibre.ev hJ b 0 (v * r) ≫ φ - biprod.snd ≫ M.fibre.ev hJ' b 0 (v * r) := by
    refine ⟨fun b => ⟨⟨fun r => biprod.fst ≫ M.fibre.ev hJ b 0 (v * r) ≫ φ - biprod.snd ≫ M.fibre.ev hJ' b 0 (v * r), fun r r' => ?_⟩,
      fun d r => ?_⟩, fun _ _ => rfl⟩
    · simp [mul_add, add_sub_add_comm]
    · simp [M.ev_smul, smul_def, M.θ_comm hJ hJ' h h' hφ]; rfl
  obtain ⟨E⟩ := nonempty_extension M.curve e ρ fun r hx => by simp [hρ, M.fibre.act_ev _ hx, M.fibre.act_ev_assoc _ hx, mul_left_comm v]
  have iso (g) : IsIso ((both J J').act g (M.curve.a.deg + g) M.curve.a.val) :=
    have m : M.curve.a.val ∈ X.deg (M.curve.a.deg + g - g) := by simpa using M.curve.a.mem
    isIso_both (hJ.isIso m (M.fibre.unitOn M.curve.unit_a)) (hJ'.isIso m (M.fibre.unitOn M.curve.unit_a))
  refine ⟨E.W, E.p ≫ { app _ := biprod.fst }, E.p ≫ { app _ := biprod.snd }, fun g => E.mono (by simp), fun g => E.isPullback (by simp) (by simp),
    E.scalar (fun b c => biprod.hom_ext _ _ (by simp [h b c]) (by simp [h' b c]))
      fun c => ⟨_, (M.fibre.commutes c).trans (IsScalarTower.algebraMap_apply ..), M.θ_scalar hJ' h' c⟩,
    fun a b x => E.kills (fun _ => M.fibre.eq_zero) fun x m => biprod.hom_ext _ _ (by simp [hJ.kills a b x m]) (by simp [hJ'.kills a b x m]),
    fun j n q r r' => E.onRoots (onRoots_both r r') (M.line ⟨j, n⟩) ?_, fun {N b} f ⟨van, r, sp, hr⟩ => ?_⟩
  · obtain ⟨_, t, c, z⟩ := r' 0
    rwa [← show t = Acts.θ (M.τ ⟨j, n⟩) from (cancel_mono _).1 (Eq.trans c (M.isCoord hJ' ⟨j, n⟩).symm)]
  have eq (n) : ρ b (r n) = biprod.fst ≫ hJ.frac (f n) ≫ φ - biprod.snd ≫ hJ'.frac (f n) := by
    rw [hρ, M.fibre.frac_eq hJ _ (hr n), M.fibre.frac_eq hJ' _ (hr n)]
  refine ⟨fun n => ?_, fun g z z' => E.eq_zero van (biprod.hom_ext _ _ (by simpa using z) (by simpa using z')), fun u u' q => ?_⟩
  · obtain ⟨m, m'⟩ := sp.le (Submodule.subset_span ⟨n, rfl⟩)
    simpa [eq, sub_eq_zero] using (E.agree m).symm.trans (E.vanish m')
  · obtain ⟨l, a, z⟩ := Edge.exists_glue (ρ := ρ b) (biprod.lift u u') fun x m =>
      comp_span_eq_zero (Set.forall_mem_range.2 fun n => by simp [eq, q]) x (sp.ge m)
    obtain ⟨g, hg, -⟩ := E.lift _ l a z
    exact ⟨g, by simp [reassoc_of% hg], by simp [reassoc_of% hg]⟩

end RamanujanBound.Average.Edge
