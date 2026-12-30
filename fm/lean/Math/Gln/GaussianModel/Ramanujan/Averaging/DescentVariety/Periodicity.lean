import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Basic

namespace RamanujanBound.Average.Roots

open CategoryTheory Limits Variety Function Stage

noncomputable section

variable {k : Type} [Field k] {P : Variety k} {B : P.Params} {R : Roots B} {n : ℕ} {I : Ideal P.A} {G : Graph (horizontal B I) n}
  {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem first_notMem (i) {z} (h : (family B).Horizontal z) : R.first i ∉ z.ideal := fun m =>
  AlgebraicIndependent.ne_zero h (R.e i) (by simp [Family.coord, Ideal.mem_of_dvd _ (R.first_dvd i) m])

variable [P.Integral]

variable (R G) in
theorem relation (z w j l) : (R.toBase n).ring (G.bot z).val * (coord R.Q j).val * (R.toBase n).ring (G.top w l).val -
    (R.toBase n).ring (G.bot w).val * (coord R.Q l).val * (R.toBase n).ring (G.top z j).val ∈ G.ideal.map (R.toProd n).ring := by
  simpa only [map_sub, map_mul, toProd_fst, toProd_coord] using Ideal.mem_map_of_mem (R.toProd n).ring (G.relation z w j l)

omit [P.Integral] in
theorem exists_coord (y : (R.stage n).Point) : ∃ j, (coord R.Q j).val ∉ y.ideal := by
  by_contra! h
  refine (R.Q.snd _).irr_not_le y ((Fintype.prod_unique (M := Ideal (MvPolynomial (Fin n) k)) _).le.trans (Ideal.span_le.2 ?_))
  rintro _ ⟨j, -, rfl⟩
  exact h j

variable (R G) in
abbrev ModuleAutFamily := ∀ (M : Type) (_ : AddCommGroup M) (_ : Module (R.stage n).A M), PLift (R.Lies G M) → M ≃ₗ[(R.stage n).A] M

variable (R G) in
def fracs : Subgroup (Multiplicative (R.stage n).G × R.ModuleAutFamily G) where
  carrier := {u | ∃ (ι : Type) (s t : ι → (R.stage n).Form), Avoids _ ((R.toBase n).pt ⁻¹' horizontal B I) s ∧
    Avoids _ ((R.toBase n).pt ⁻¹' horizontal B I) t ∧ (∀ i, (t i).deg = (s i).deg + u.1.toAdd) ∧
      ∀ M (a : AddCommGroup M) (b : Module (R.stage n).A M) h i m, (s i).val • u.2 M a b h m = (t i).val • m}
  one_mem' := ⟨Unit, 1, 1, fun x _ => ⟨(), x.ideal.one_notMem⟩, fun x _ => ⟨(), x.ideal.one_notMem⟩, by simp, fun _ _ _ _ _ _ => rfl⟩
  inv_mem' {u} := fun ⟨ι, s, t, a, b, d, e⟩ => ⟨ι, t, s, b, a, by simp [d], fun M a b h i m =>
    (e M a b h i _).symm.trans (congrArg _ ((u.2 M a b h).apply_symm_apply m))⟩
  mul_mem' {u v} := fun ⟨ι, s, t, a, b, d, e⟩ ⟨κ, s', t', a', b', d', e'⟩ => ⟨ι × κ, _, _, a.mul a', b.mul b', fun i => by simp [d, d']; abel,
    fun M a b h i m => show (_ * _) • u.2 M a b h (v.2 M a b h m) = (_ * _) • m by rw [mul_smul, smul_comm, e, smul_comm, e', mul_smul]⟩

omit [P.Integral] in
theorem exists_fracs {ι : Type} {s t : ι → (R.stage n).Form} {d} (a : Avoids _ ((R.toBase n).pt ⁻¹' horizontal B I) s)
    (b : Avoids _ ((R.toBase n).pt ⁻¹' horizontal B I) t) (deg : ∀ i, (t i).deg = (s i).deg + d)
    (e : ∀ i j, (s i).val * (t j).val - (s j).val * (t i).val ∈ G.ideal.map (R.toProd n).ring) :
    ∃ u : R.ModuleAutFamily G, (.ofAdd d, u) ∈ R.fracs G ∧ ∀ M (a : AddCommGroup M) (b : Module (R.stage n).A M) h i m, (s i).val • u M a b h m = (t i).val • m := by
  choose u hu using fun (M : Type) (_ : AddCommGroup M) (_ : Module (R.stage n).A M) (h : PLift (R.Lies G M)) =>
    exists_unit h.1.saturated a b fun i j => Module.mem_annihilator.1 (h.1.annihilator (e i j))
  exact ⟨u, ⟨ι, s, t, a, b, deg, hu⟩, hu⟩

omit [P.Integral] in
variable (R G) in
theorem exists_lines : ∃ u : R.Q.G → R.ModuleAutFamily G, u 0 = 1 ∧
    ∀ b, (.ofAdd ((R.Q.fst _).deg (R.π.deg (R.retract b) - b)), u (R.π.deg (R.retract b) - b)) ∈ R.fracs G := by
  let H := (Subgroup.toAddSubgroup' ((R.fracs G).map (.fst ..))).comap (R.Q.fst _).deg
  have unit (t : R.Q.Form) (h : ∀ y, (R.toBase n).pt y ∈ horizontal B I → (R.Q.fst _).ring t.val ∉ y.ideal) : t.deg ∈ H :=
    let ⟨_, m, _⟩ := exists_fracs (G := G) (s := fun _ : Unit => 1) (t := fun _ => (R.Q.fst _).form t) (fun x _ => ⟨(), x.ideal.one_notMem⟩)
      (fun y m => ⟨(), h y m⟩) (fun _ => (zero_add _).symm) fun _ _ => by rw [sub_self]; exact zero_mem _
    ⟨_, m, rfl⟩
  have le : ⊤ ≤ H.comap (R.π.deg.comp R.retract - .id _) := R.degrees.ge.trans <| (AddSubgroup.closure_le _).2 <| by
    rintro _ (⟨g, rfl⟩ | ⟨i, rfl⟩)
    · simp [R.retract_deg]
    refine H.sub_mem (unit (R.π.form ⟨_, _, R.first_mem i⟩) fun y hy m => first_notMem i hy.2 ((Map.mem_pt _ (R.first_mem i)).2 m))
      (unit ((R.L i).form 0) fun y hy m => ?_)
    exact MvPolynomial.X_ne_zero (R := k) (i, (0 : Fin 2)) <| (generic_lines y).2 hy.2
      ⟨_, MvPolynomial.X (i, 0), MvPolynomial.isWeightedHomogeneous_X k _ _⟩ (by rwa [MvPolynomial.aeval_X])
  have ex (d) : ∃ u : R.ModuleAutFamily G, (d = 0 → u = 1) ∧ (d ∈ H → (.ofAdd ((R.Q.fst _).deg d), u) ∈ R.fracs G) := by
    obtain rfl | ne := eq_or_ne d 0
    · exact ⟨1, fun _ => rfl, fun _ => by rw [map_zero]; exact Subgroup.one_mem _⟩
    by_cases m : d ∈ H
    · obtain ⟨⟨_, u⟩, m, rfl⟩ := m
      exact ⟨u, (ne · |>.elim), fun _ => m⟩
    · exact ⟨1, fun _ => rfl, (m · |>.elim)⟩
  choose u z m using ex
  exact ⟨u, z 0 rfl, fun b => m _ (le (AddSubgroup.mem_top b))⟩

variable (R G) in
theorem exists_space : ∃ u : R.ModuleAutFamily G, (.ofAdd ((R.toBase n).deg G.deg - (0, (1 : ℤ))), u) ∈ R.fracs G ∧
    ∀ M (a : AddCommGroup M) (b : Module (R.stage n).A M) h (p : horizontal B I × Fin n) m,
      ((R.toBase n).form (G.bot p.1) * coord R.Q p.2).val • u M a b h m = ((R.toBase n).form (G.top p.1 p.2)).val • m := by
  refine exists_fracs (fun y hy => ?_) (fun y hy => ?_) (fun p => ?_) fun _ _ => R.relation G _ _ _ _
  · obtain ⟨j, h⟩ := exists_coord y
    exact ⟨(⟨_, hy⟩, j), y.isPrime.mul_notMem (mt (Map.mem_pt _ (Form.mem _)).2 (G.bot_notMem ⟨_, hy⟩)) h⟩
  · obtain ⟨j, h⟩ := G.top_notMem ⟨_, hy⟩
    exact ⟨(⟨_, hy⟩, j), mt (Map.mem_pt _ (Form.mem _)).2 h⟩
  · rw [Map.form_deg, G.deg_top, map_add, Form.deg_mul, add_assoc]
    exact congrArg _ (add_sub_cancel ..).symm

section
variable {M N : Type} [AddCommGroup M] [Module (R.stage n).A M] [AddCommGroup N] [Module (R.stage n).A N]

def Lies.period (h : R.Lies G M) (b : (R.stage n).G) : M ≃ₗ[(R.stage n).A] M :=
  (R.exists_lines G).choose (R.π.deg (R.retract b.1) - b.1) M _ _ ⟨h⟩ * (R.exists_space G).choose M _ _ ⟨h⟩ ^ (show ℤ from b.2)

theorem Lies.period_mk (h : R.Lies G M) (b : R.Q.G) (m : ℤ) :
    h.period (b, m) = (R.exists_lines G).choose (R.π.deg (R.retract b) - b) M _ _ ⟨h⟩ * (R.exists_space G).choose M _ _ ⟨h⟩ ^ m := rfl

variable (R G) in
theorem period_spec (b) : ∃ (ι : Type) (s t : ι → (R.stage n).Form), Avoids _ ((R.toBase n).pt ⁻¹' horizontal B I) s ∧
    (∀ i, (t i).deg = (s i).deg + ((R.toBase n).deg (R.δ G b) - b)) ∧
      ∀ (M : Type) [AddCommGroup M] [Module (R.stage n).A M] (h : R.Lies G M) i m, (s i).val • h.period b m = (t i).val • m := by
  obtain ⟨b, m : ℤ⟩ := b
  obtain ⟨ι, s, t, a, -, d, e⟩ := Subgroup.mul_mem _ ((R.exists_lines G).choose_spec.2 b) (zpow_mem (R.exists_space G).choose_spec.1 m)
  refine ⟨ι, s, t, a, fun i => (d i).trans (congrArg _ ?_), fun M _ _ h => e M _ _ ⟨h⟩⟩
  change ((R.π.deg (R.retract b) - b, 0) + m • ((R.π.deg G.deg, 0) - (0, 1)) : R.Q.G × ℤ) = (R.π.deg (R.retract b + m • G.deg), 0) - (b, m)
  simp [sub_add_eq_add_sub]

theorem Lies.period_coord (h : R.Lies G M) (b : (R.stage n).G) (j m) :
    (R.toBase n).ring G.den.val • h.period ((0, (1 : ℤ)) + b) ((R.Q.snd (space k (Fin n))).ring (MvPolynomial.X j) • m) =
      (R.toBase n).ring (G.num j) • h.period b m := by
  have e : (R.toBase n).ring G.den.val • (R.exists_space G).choose M _ _ ⟨h⟩ ((coord R.Q j).val • m) = (R.toBase n).ring (G.num j) • m :=
    h.saturated.eq fun y hy => ⟨(R.toBase n).form (G.bot ⟨_, hy⟩), mt (Map.mem_pt _ (Form.mem _)).2 (G.bot_notMem ⟨_, hy⟩), by
      rw [smul_comm, map_smul, smul_smul (Form.val _), ← Form.val_mul, (R.exists_space G).choose_spec.2 M _ _ ⟨h⟩ (⟨_, hy⟩, j)]
      simp only [smul_smul, Map.form_val, ← map_mul, mul_comm G.den.val, G.top_mul]⟩
  obtain ⟨b, l : ℤ⟩ := b
  rw [← map_smul (h.period (b, l)), ← e, map_smul (h.period (b, l))]
  change _ • h.period (0 + b, (1 + l : ℤ)) _ = _
  rw [period_mk, period_mk, zero_add, add_comm, zpow_add_one]
  rfl

theorem Lies.period_natural (h : R.Lies G M) (h' : R.Lies G N) (f : M →ₗ[(R.stage n).A] N) (b m) : f (h.period b m) = h'.period b (f m) := by
  obtain ⟨ι, s, t, a, -, e⟩ := R.period_spec G b
  exact h'.saturated.cancel a fun i => by rw [← map_smul, e, e, map_smul]

theorem Lies.period_add (h : R.Lies G M) (g b) : h.period ((R.toBase n).deg g + b) = h.period b := by
  obtain ⟨b, l : ℤ⟩ := b
  change h.period (R.π.deg g + b, (0 + l : ℤ)) = _
  rw [period_mk, period_mk, zero_add, map_add, map_add, retract_deg, add_sub_add_left_eq_sub]

theorem Lies.period_deg (h : R.Lies G M) (g m) : h.period ((R.toBase n).deg g) m = m := by
  change h.period (R.π.deg g, (0 : ℤ)) m = _
  rw [period_mk, retract_deg, sub_self, (R.exists_lines G).choose_spec.1]
  rfl

theorem Lies.period_mem {M : (R.stage n).Mod} (h : R.Lies G M) {b c c'} (e : c' + b = c + (R.toBase n).deg (R.δ G b)) {m : M} :
    h.period b m ∈ M.deg c' ↔ m ∈ M.deg c := by
  obtain ⟨ι, s, t, a, d, eq⟩ := R.period_spec G b
  obtain rfl : c' = c + ((R.toBase n).deg (R.δ G b) - b) := by rw [← add_sub_assoc, ← e, add_sub_cancel_right]
  let u : M ⟶ M.twist ((R.toBase n).deg (R.δ G b) - b) := ⟨(h.period b).toLinearMap, fun hm => h.saturated.mem_deg fun y hy =>
    let ⟨i, n⟩ := a y hy
    ⟨s i, n, by rw [LinearEquiv.coe_coe, eq]; exact M.smul_mem' (t i).mem hm (by rw [d]; abel)⟩⟩
  exact ⟨Mod.mem_of_injective (u := u) (h.period b).injective, u.map_mem⟩

theorem Lies.period_mem' {M : (R.stage n).Mod} (h : R.Lies G M) {b} {m : M} : h.period b m ∈ M.deg ((R.toBase n).deg (R.δ G b)) ↔ m ∈ M.deg b :=
  h.period_mem (add_comm ..)

theorem Lies.smul_eq_zero {M : (R.stage n).Mod} (h : R.Lies G M) {x : (R.stage n).A}
    (e : ∀ g, ∀ m ∈ M.deg ((R.toBase n).deg g), x • m = 0) (m : M) : x • m = 0 := by
  induction m using M.induction with
  | mem b m hm => exact (h.period b).map_eq_zero_iff.1 (by rw [map_smul, e _ _ (h.period_mem'.2 hm)])
  | add _ _ a b => rw [smul_add, a, b, add_zero]

end

variable {M N : (R.stage n).Sheaf C} (h : R.Lies G M.el) (h' : R.Lies G N.el) {b b' : (R.stage n).G} {g g' : P.G}

omit [P.Integral] in
theorem _root_.RamanujanBound.Average.Stage.of_ext {X : Variety k} (M : X.Sheaf C) {A : C} {a} {u v : A ⟶ M.obj a}
    (e : ∀ m, M.of (FreydMitchellEmbedding C) a ((FreydMitchellEmbedding C).map u m) = M.of (FreydMitchellEmbedding C) a ((FreydMitchellEmbedding C).map v m)) : u = v :=
  (FreydMitchellEmbedding C).map_injective (ModuleCat.hom_ext (LinearMap.ext fun m => M.of_injective _ _ (e m)))

theorem Lies.exists_iso (e : R.δ G b = g) :
    ∃ u : M.obj b ≅ M.obj ((R.toBase n).deg g), ∀ m, M.of (FreydMitchellEmbedding C) _ ((FreydMitchellEmbedding C).map u.hom m) = h.period b (M.of (FreydMitchellEmbedding C) b m) := by
  subst e
  have op (r) := h.period_natural h (M.op (FreydMitchellEmbedding C) r).hom b
  obtain ⟨u, hu⟩ := GrMod.exists_app (h.period b).toAddMonoidHom b _ (fun _ => h.period_mem'.2) fun r m => (op r m).symm
  obtain ⟨v, hv⟩ := GrMod.exists_app (h.period b).symm.toAddMonoidHom ((R.toBase n).deg (R.δ G b)) b
    (fun m hm => h.period_mem'.1 (((h.period b).apply_symm_apply m).symm ▸ hm)) fun r m => (h.period b).injective (by simp [← op])
  refine ⟨⟨u, v, of_ext M fun m => ?_, of_ext M fun m => ?_⟩, hu⟩ <;> simp only [Functor.map_comp, ModuleCat.comp_apply, hu, hv] <;> simp

def Lies.periodIso (e : R.δ G b = g) : M.obj b ≅ M.obj ((R.toBase n).deg g) := (h.exists_iso e).choose

theorem Lies.of_periodIso (e : R.δ G b = g) (m) : M.of (FreydMitchellEmbedding C) _ ((FreydMitchellEmbedding C).map (h.periodIso e).hom m) = h.period b (M.of (FreydMitchellEmbedding C) b m) :=
  (h.exists_iso e).choose_spec m

@[reassoc] theorem Lies.periodIso_natural (f : M ⟶ N) (e : R.δ G b = g) : f.app b ≫ (h'.periodIso e).hom = (h.periodIso e).hom ≫ f.app _ :=
  of_ext N fun m => by simp only [Functor.map_comp, ModuleCat.comp_apply, of_periodIso, ← GrMod.modMap_of, h.period_natural h']

@[reassoc] theorem Lies.act_periodIso (e : R.δ G b = g) (e' : R.δ G b' = g') {l} {x : P.A} (hx : x ∈ P.deg l) (hb : (R.toBase n).deg l + b = b') :
    M.act b b' ((R.toBase n).ring x) ≫ (h.periodIso e').hom = (h.periodIso e).hom ≫ M.act _ _ ((R.toBase n).ring x) := of_ext M fun m => by
  simp only [Functor.map_comp, ModuleCat.comp_apply]
  rw [of_periodIso, ← M.smul_of _ (Map.map_mem _ hx) hb, ← M.smul_of _ (Map.map_mem _ hx) (by rw [← e', ← hb, map_add, δ_deg, map_add, e]),
    of_periodIso, map_smul, ← hb, period_add]

def Lies.resTwist (b) : R.res (M.twist b) ≅ (R.res M).twist (R.δ G b) :=
  haveI e (g) : R.δ G ((R.toBase n).deg g + b) = g + R.δ G b := by rw [map_add, δ_deg]
  GrMod.isoMk (fun g => h.periodIso (e g)) <| GrMod.Hom.comm <|
    GrMod.homMk (E := R.res (M.twist b)) (F := (R.res M).twist (R.δ G b)) (fun g => (h.periodIso (e g)).hom) fun a c x hx => by
      rw [GrMod.restrict_act _ _ _ _ hx]
      exact (h.act_periodIso (e a) (e c) hx (by rw [map_sub]; abel)).trans (congrArg _ (GrMod.restrict_act _ _ (fun _ _ => (R.toBase n).map_mem) M (by simpa using hx)).symm)

theorem Lies.periodIso_deg : h.periodIso (R.δ_deg G g) = .refl _ := Iso.ext <| of_ext M fun m => by
  rw [of_periodIso, period_deg, Iso.refl_hom, CategoryTheory.Functor.map_id]; rfl

theorem Lies.map_periodIso (e : R.δ G b = g) : F.map (h.periodIso e).hom = ((h.map F).periodIso e).hom := by
  obtain ⟨ι, s, t, a, d, eq⟩ := R.period_spec G b
  refine of_ext (M.map F) fun m => (h.map F).saturated.cancel a fun i => ?_
  have d : (t i).deg + b = (s i).deg + (R.toBase n).deg g := by rw [d, e]; abel
  have : (h.periodIso e).hom ≫ M.act _ ((s i).deg + (R.toBase n).deg g) (s i).val = M.act _ _ (t i).val := of_ext M fun m => by
    rw [Functor.map_comp, ModuleCat.comp_apply, ← M.smul_of _ (s i).mem rfl, of_periodIso, eq, M.smul_of _ (t i).mem d]
  rw [of_periodIso, eq, GrMod.smul_of _ _ (s i).mem rfl, GrMod.smul_of _ _ (t i).mem d, GrMod.map_act, GrMod.map_act, ← this]
  simp only [Functor.map_comp, ModuleCat.comp_apply]

end

end RamanujanBound.Average.Roots
