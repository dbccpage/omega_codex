import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.OmegaSelfAdjoint
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints
import Gln.GaussianModel.Varieties.Jets.Dimension
import Gln.GaussianModel.Varieties.Fibre.FormalJets.SoundSheaves
import Gln.GaussianModel.Varieties.Fibre.Generic.GraphIdealPower

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound Function Finset TensorProduct

theorem finrank_le_of_conditions {k M J : Type} [Field k] [AddCommGroup M] [Module k M] [Fintype J] {P : Type} [AddCommGroup P] [Module k P] (f : J → M →ₗ[k] P)
    (N : Submodule k M) [FiniteDimensional k N] {V W : Submodule k P} [FiniteDimensional k W] (le : V ≤ W) (h : ∀ j, N ≤ W.comap (f j)) :
    (finrank k N : ℝ) ≤ finrank k ↥(N ⊓ ⨅ j, V.comap (f j)) + Fintype.card J * (finrank k W - finrank k V) := by
  let g := LinearMap.pi fun j => (V.comap W.subtype).mkQ ∘ₗ (f j).restrict (h j)
  rw [← g.finrank_range_add_finrank_ker, ← (V.comap W.subtype).finrank_quotient_add_finrank, (Submodule.comapSubtypeEquivOfLe le).finrank_eq, ← N.finrank_map_subtype_eq,
    show g.ker.map N.subtype = N ⊓ ⨅ j, V.comap (f j) by ext; simp [g, funext_iff, and_comm]]
  have := g.range.finrank_le.trans_eq (by simp [finrank_pi_fintype] : _ = Fintype.card J * finrank k (W ⧸ V.comap W.subtype))
  rify at this ⊢; linarith

variable {A J P P' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] [Fintype J]

abbrev spread [DecidableEq J] : Qbar ⊗[A] (J → P) ≃ₗ[Qbar] J → Qbar ⊗[A] P := piRight A Qbar Qbar fun _ => P

theorem mem_baseChange_iff {F : Submodule A P} {x} : x ∈ F.baseChange Qbar ↔ F.mkQ.baseChange Qbar x = 0 :=
  (lTensor_exact Qbar (LinearMap.exact_subtype_mkQ F) F.mkQ_surjective x).symm

theorem mem_baseChange_iInf {P' : J → Type} [∀ j, AddCommGroup (P' j)] [∀ j, Module A (P' j)] (f : ∀ j, P →ₗ[A] P' j) (F : ∀ j, Submodule A (P' j)) {x}
    (h : ∀ j, (f j).baseChange Qbar x ∈ (F j).baseChange Qbar) : x ∈ (⨅ j, (F j).comap (f j)).baseChange Qbar := by
  classical
  let g := LinearMap.pi fun j => (F j).mkQ ∘ₗ f j
  rw [show ⨅ j, (F j).comap (f j) = g.ker by simp [g, LinearMap.ker_pi, LinearMap.ker_comp]]
  refine (Flat.lTensor_exact Qbar g.exact_subtype_ker_map x).1 ((piRight A Qbar Qbar _).map_eq_zero_iff.1 (funext fun j => .trans ?_ (mem_baseChange_iff.1 (h j))))
  clear h; induction x with | tmul => rfl | add _ _ a b => simp only [map_add, Pi.add_apply, a, b]

theorem finrank_baseChange_eq [IsTorsionFree A P] (F : Submodule A P) [Module.Finite A F] : finrank Qbar (F.baseChange Qbar) = finrank A F :=
  (LinearMap.finrank_range_of_inj (f := F.subtype.baseChange Qbar) (Flat.lTensor_preserves_injective_linearMap F.subtype F.subtype_injective)).trans finrank_baseChange

variable {S : Blocks} (X : Variety A) [e : Embedded X S] [base : Jets.Base X] (u : S.ι → ℕ)

def spot (p : S.Spot) : (S.prod S).Mark := join p.mark (p.dual 1)

abbrev thickDiagonalForms (d b : ℕ) : Submodule A (X.prod X).A := (X.prod X).deg (d • e.unit u, b • e.unit u) ⊓ (e.thick u).restrictScalars A

instance (d b) : Module.Finite A (thickDiagonalForms X u d b) := .of_fg (((X.prod X).fg_deg _).of_le inf_le_left)

theorem exists_model (Y : Variety Qbar) [e' : Embedded Y S] : ∃ θ : Qbar ⊗[A] X.A ≃ₐ[Qbar] Y.A, (∀ f, θ (e.bar f) = e'.reduce f) ∧ (∀ x, θ (1 ⊗ₜ x) = (e.change e').ring x) ∧
    (∀ u m x, x ∈ baseChangeToQbar X u m ↔ θ x ∈ (m.ideal u).map e'.reduce) ∧ ∀ g x, x ∈ (X.deg (e.degree g)).baseChange Qbar ↔ θ x ∈ Y.deg (e'.degree g) := by
  obtain ⟨θ, h, k⟩ := exists_barEquiv X Y
  refine ⟨θ.symm, by simp [← h], by simp [← k], fun u m x => ?_, fun g x => ?_⟩
  · rw [baseChangeToQbar, ← show θ.toAlgHom.comp e'.reduce = e.bar from AlgHom.ext h, ← Ideal.map_mapₐ]; exact (Ideal.symm_apply_mem_of_equiv_iff (f := θ.toRingEquiv)).symm
  · rw [← e.change_degree e', (e.deg_le_span e' _).antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => (e.change e').map_mem)), Submodule.baseChange_eq_span]
    exact .trans (by rw [Submodule.map_span, Set.image_image]; simp [k]) (Submodule.mem_map_equiv (e := θ.toLinearEquiv) _)

omit base in
theorem map_thick (Y : Variety Qbar) [e' : Embedded Y S] : (e.thick u).map (Embedded.change (X := X.prod X) (Y := Y.prod Y) (S := S.prod S) inferInstance inferInstance).ring = e'.thick u := by
  have k := Embedded.change_reduce (X := X.prod X) (Y := Y.prod Y) (S := S.prod S) inferInstance inferInstance
  generalize Embedded.change (X := X.prod X) (Y := Y.prod Y) (S := S.prod S) _ _ = f at k
  have l i j : f.ring ((X.fst X).ring ((e.system i).val j)) = (Y.fst Y).ring ((e'.system i).val j) :=
    ((congrArg f.ring (e.prodReduce_inl e (.X ⟨i, j⟩)).symm).trans (k _)).trans (.trans (by simp) (e'.prodReduce_inl e' (.X ⟨i, j⟩)))
  have r i j : f.ring ((X.snd X).ring ((e.system i).val j)) = (Y.snd Y).ring ((e'.system i).val j) :=
    ((congrArg f.ring (e.prodReduce_inr e (.X ⟨i, j⟩)).symm).trans (k _)).trans (.trans (by simp) (e'.prodReduce_inr e' (.X ⟨i, j⟩)))
  simp only [Embedded.thick, Ideal.map_iSup, Ideal.map_pow, Embedded.diag, Ideal.map_span, ← Set.range_comp, comp_def, Embedded.minor, map_sub, map_mul, l, r]

theorem spot_turn (σ) (p : S.Spot) : ∃ q, (spot p).turn (Sum.elim σ σ) = spot q := by
  refine ⟨(fun k => ⟨σ k ∘ (p.1 k).1, by simpa [funext_iff] using (p.1 k).2.1, fun f m =>
    (MvPolynomial.comp_aeval_apply _ (σ k).toIntAlgHom f).symm.trans (by rw [(p.1 k).2.2 f m, map_zero])⟩, p.2), funext ?_⟩
  have h k (x : (S.factor k).Var → Qbar) : MvPolynomial.map (σ k) '' {f | f.eval x = 0} = {f | f.eval (σ k ∘ x) = 0} :=
    .trans (congrArg _ (by ext; simp [← MvPolynomial.eval₂_comp]))
      (Set.image_preimage_eq _ (MvPolynomial.map_surjective _ (Algebra.IsAlgebraic.algHom_bijective (σ k).toRatAlgHom).2))
  rintro (k | k) <;> exact congrArg (fun s => [(s, _)]) (h k _)

theorem ideal_spot (Y : Variety Qbar) [e : Embedded Y S] (u p) : ((spot p).ideal (Sum.elim u u)).map (Embedded.reduce (X := Y.prod Y)) = Jets.pairIdeal Y 1 u p := by
  rw [spot, ideal_join, Ideal.map_sup]
  exact congrArg₂ _ ((Ideal.map_map ..).trans ((congrArg (Ideal.map · _) (RingHom.ext (e.prodReduce_inl e))).trans (Ideal.map_map e.reduce.toRingHom (Y.fst Y).ring).symm))
    ((Ideal.map_map ..).trans ((congrArg (Ideal.map · _) (RingHom.ext (e.prodReduce_inr e))).trans (Ideal.map_map e.reduce.toRingHom (Y.snd Y).ring).symm))

theorem mem_spot {x} (m : x ∈ e.thick u) (p) : (1 : Qbar) ⊗ₜ x ∈ baseChangeToQbar (X.prod X) (Sum.elim u u) (spot p) := by
  obtain ⟨θ, -, one, mk, -⟩ := exists_model (X.prod X) ((S.var Qbar).prod (S.var Qbar))
  rw [mk, one, ideal_spot]
  exact Jets.thick_le_pairIdeal 1 u p (by simpa using (map_thick X u (S.var Qbar)).le (Ideal.mem_map_of_mem _ m))

theorem eventually_formsIn (Y : Variety Qbar) [e : Embedded Y S] : ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, ∀ ε > 0, ∃ s : Finset S.Spot, ∀ u : S.ι → ℕ, (∀ k, 0 < u k) →
    ∀ v ∈ Set.Icc (a • u) (b • u), ∀ w ∈ Set.Icc (a • u) (b • u), finrank Qbar (Class.formsIn (Class.meet (Y.prod Y) (spot '' s) (Sum.elim u u)) (Sum.elim (v ·) (w ·))) ≤
      finrank Qbar (Class.formsIn (S := S.prod S) (e.thick u) (Sum.elim (v ·) (w ·))) + ε * S.vol (u ·) ^ 2 := by
  filter_upwards [Jets.exists_spots Y, Jets.finrank_thick_le Y] with a spots count b ε ε0
  obtain ⟨C, count⟩ := count b
  obtain ⟨η, η0, η1, small⟩ := ((eventually_mem_nhdsWithin (s := .Ioi 0)).and (((eventually_lt_nhds one_pos).and
    (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).eventually_le_const ε0)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨s, spots⟩ := spots b (1 - η) 1 (sub_lt_self _ η0) le_rfl
  refine ⟨s, fun u pos v hv w hw => ?_⟩
  have dim (I : Ideal (Y.prod Y).A) [(Y.prod Y).Homog I] g : finrank Qbar (((Y.prod Y).O.sub I).deg (Embedded.degree g)) = finrank Qbar (Class.formsIn I g) :=
    ((I.restrictScalars Qbar).finrank_map_subtype_eq _).symm.trans (LinearEquiv.ofEq _ _ (Submodule.map_comap_subtype ..)).finrank_eq
  refine .trans (Nat.cast_le.2 ((Submodule.finrank_mono fun x m => ?_).trans (dim _ (Sum.elim (v ·) (w ·))).ge))
    ((count ⟨u, u, pos, le_rfl⟩ (fun i => ⌈(1 - η) * u i⌉₊) η η0.le (fun i => Nat.ceil_le.2 (mul_le_of_le_one_left (by simp) (sub_le_self _ η0.le)))
    (fun i => Nat.ceil_pos.2 (mul_pos (sub_pos.2 η1) (Nat.cast_pos.2 (pos i)))) (fun i => by linarith only [Nat.le_ceil ((1 - η) * u i)]) v hv w hw).trans
      (add_le_add (Nat.cast_le.2 (dim _ (Sum.elim (v ·) (w ·))).le) (mul_le_mul_of_nonneg_right small (sq_nonneg _))))
  obtain ⟨⟨v, rfl⟩, w, rfl⟩ := And.intro (exists_add_of_le hv.1) (exists_add_of_le hw.1)
  refine ⟨spots u pos v (le_add_self.trans hv.2) w (le_add_self.trans hw.2) _ ?_ fun p n => (ideal_spot Y u p).le (Ideal.mem_iInf.1 (Ideal.mem_iInf.1 m.1 _) ⟨p, n, rfl⟩), m.2⟩
  simp only [← Embedded.unit_times, ← Embedded.unit_plus]; exact m.2

theorem degree_pair {k : Type} [CommRing k] (X : Variety k) [e : Embedded X S] (d b : ℕ) : ((d • e.unit u, b • e.unit u) : (X.prod X).G) =
    Embedded.degree (X := X.prod X) (S := S.prod S) (Sum.elim ((d • u) ·) ((b • u) ·)) := Prod.ext (e.unit_times ..).symm (e.unit_times ..).symm

theorem finrank_thickDiagonalForms (d b : ℕ) :
    finrank Qbar (Class.formsIn (S := S.prod S) ((S.embedded Qbar).thick u) (Sum.elim ((d • u) ·) ((b • u) ·))) ≤ finrank A (thickDiagonalForms X u d b) := by
  obtain ⟨θ, -, one, -⟩ := exists_model (X.prod X) ((S.var Qbar).prod (S.var Qbar))
  have := (inferInstance : Jets.Base (X.prod X)).flat
  have : FiniteDimensional Qbar ((thickDiagonalForms X u d b).baseChange Qbar) := LinearMap.finiteDimensional_range _
  rw [← finrank_baseChange_eq (thickDiagonalForms X u d b), ← θ.toLinearEquiv.finrank_map_eq]
  refine Submodule.finrank_mono ?_
  rw [← map_thick X, Fibre.Generic.formsIn_map, ← degree_pair]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 fun x m => ⟨_, Submodule.tmul_mem_baseChange_of_mem 1 m.symm, one x⟩)

theorem eventually_spots : ∀ᶠ a in atTop, ∀ d ≥ a, ∀ b ≥ a, ∀ ε > 0, ∃ s : Finset S.Spot, ∀ᶠ u in atTop,
    finrank Qbar (cutBy (X.prod X) (Sum.elim u u) (d • e.unit u, b • e.unit u) (spot '' s)) ≤ finrank A (thickDiagonalForms X u d b) + ε * S.vol (u ·) ^ 2 := by
  letI Y := S.var Qbar
  have := (inferInstance : Jets.Base (X.prod X)).flat
  refine (eventually_formsIn Y).mono fun a h d hd b hb ε p => (h (d + b) ε p).imp fun s h => (eventually_ge_atTop 1).mono fun u pos => ?_
  obtain ⟨θ, -, one, mk, deg⟩ := exists_model (X.prod X) (Y.prod Y)
  refine .trans ?_ ((h u pos (d • u) ⟨by gcongr, by gcongr <;> simp⟩ (b • u) ⟨by gcongr, by gcongr <;> simp⟩).trans (add_le_add ?_ le_rfl)) <;> rw [Nat.cast_le]
  · refine (θ.toLinearEquiv.finrank_map_eq _).ge.trans (Submodule.finrank_mono ?_)
    rintro _ ⟨x, ⟨m, k⟩, rfl⟩
    exact ⟨Ideal.mem_iInf.2 fun _ => Ideal.mem_iInf.2 fun n => (mk ..).1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 k _) n), (deg ..).1 (degree_pair u X d b ▸ m)⟩
  · exact finrank_thickDiagonalForms X u d b

variable {X}

def onward (T : Set (S.Mark × (ℕ → S.Mark))) (s : Set S.Spot) : Set (S.Mark × (ℕ → S.Mark)) :=
  (fun m => (.zero, Nat.rec m.1 fun i _ => m.2 i)) '' T ∪ (fun p => (p.mark, Nat.rec (p.dual 1) fun _ _ => .zero)) '' s

variable {u}

theorem mem_marked {w b T f} : f ∈ Ord.marked X u w b T ↔ (∀ i, f i ∈ (X.deg (b • e.unit u)).baseChange Qbar) ∧ ∀ m ∈ T, ∀ c, Kills X u w m.2 c → ∑ i, c i • f i ∈ baseChangeToQbar X u m.1 := by
  simp [Ord.marked, baseChangeToQbar, -Prod.forall]

instance finite_marked (w b T) : FiniteDimensional Qbar (Ord.marked X u w b T) := 
  Module.Finite.of_fg ((Submodule.fg_pi (p := fun _ : Word X u w => (X.deg ((b : ℕ) • e.unit u)).baseChange Qbar) fun _ => .of_finite).of_le inf_le_left)

variable (u) in
abbrev Ord.baseChangeToQbar (E : Ord X) (b : ℕ) : Submodule Qbar (Word X u E.word → Qbar ⊗[A] X.A) :=
  Submodule.span Qbar ((fun (f : Word X u E.word → X.A) i => (1 : Qbar) ⊗ₜ[A] f i) '' E.deg u b)

theorem Ord.baseChangeToQbar_eq {E : Ord X} {b : ℕ} {F : Submodule A (Word X u E.word → X.A)} (eq : E.deg u b = F) : E.baseChangeToQbar u b = (F.baseChange Qbar).map spread.toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image, ← eq]; rfl

variable (u) in
def Ord.Fits (E : Ord X) (b : ℕ) (T : Set (S.Mark × (ℕ → S.Mark))) (ε : ℝ) : Prop :=
  E.baseChangeToQbar u b ≤ marked X u E.word b T ∧ finrank Qbar (marked X u E.word b T) ≤ finrank Qbar (E.baseChangeToQbar u b) + ε * S.vol (u ·) ^ (E.word.length + 1)

theorem baseChangeToQbar_nil (u b) : (Ord.ofWord X []).baseChangeToQbar u b = Ord.marked X u [] b ∅ :=
  le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2 fun f m => mem_marked.2 ⟨fun i => Submodule.tmul_mem_baseChange_of_mem 1 (by simpa using m.2 i), nofun⟩)) fun f m =>
    (Submodule.span_le (p := ((Ord.ofWord X []).baseChangeToQbar u b).comap (.pi fun _ => .id))).2 (Set.image_subset_iff.2 fun x m => Submodule.subset_span ⟨fun _ => x, ⟨trivial, fun _ => by simpa⟩, rfl⟩)
      ((Submodule.baseChange_eq_span Qbar _).le (m.1 () trivial))

theorem Ord.Cut.fits {E : Ord X} {s a b} (h : E.Cut s a) (l : a ≤ b) : ∀ ε > 0, ∃ T : Set _, T.Finite ∧ ∀ᶠ n : ℕ in atTop, E.Fits (n • s) b T ε := h b l

variable {w : List ℕ} {d b : ℕ} {T : Set (S.Mark × (ℕ → S.Mark))} {s : Set S.Spot} {E : Ord X}

def expandBar (φ : Dual Qbar (Qbar ⊗[A] X.A)) : (Word X u (d :: w) → Qbar ⊗[A] X.A) →ₗ[Qbar] Word X u w → Qbar ⊗[A] X.A :=
  .pi fun i => ∑ p, (φ ∘ₗ .proj (p, i)).smulRight (1 ⊗ₜ (basis X u d p).1)

def linkBar (i : Word X u w) : (Word X u (d :: w) → Qbar ⊗[A] X.A) →ₗ[Qbar] Qbar ⊗[A] (X.prod X).A := (link X u d i).baseChange Qbar ∘ₗ spread.symm.toLinearMap

theorem linkBar_spread (i : Word X u w) (x) : linkBar (d := d) i (spread x) = (link X u d i).baseChange Qbar x := congrArg _ (spread.symm_apply_apply x)

theorem mem_onward (pos : ∀ k, 0 < u k) {f} : f ∈ Ord.marked X u (d :: w) b (onward T s) ↔ (∀ i, f i ∈ (X.deg (b • e.unit u)).baseChange Qbar) ∧
    (∀ φ, expandBar φ f ∈ Ord.marked X u w d T) ∧ ∀ p ∈ s, ∀ i, linkBar i f ∈ baseChangeToQbar (X.prod X) (Sum.elim u u) (spot p) := by
  have dual m x : x ∈ baseChangeToQbar X u m ↔ ∀ φ : Dual Qbar _, baseChangeToQbar X u m ≤ φ.ker → φ x = 0 := by
    simpa [SetLike.le_def] using (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (baseChangeToQbar X u m) x).symm
  have key m n : (∀ c, Kills X u (d :: w) n c → ∑ i, c i • f i ∈ baseChangeToQbar X u m) ↔
      ∀ φ : Dual Qbar _, baseChangeToQbar X u m ≤ φ.ker → ∀ c, Kills X u w (n <| · + 1) c → ∑ i, c i • expandBar φ f i ∈ baseChangeToQbar X u (n 0) := by
    have k (φ ψ : Dual Qbar _) (c : _ → Qbar) : φ (∑ i : _ × _, (ψ (1 ⊗ₜ (basis X u d i.1).1) * c i.2) • f i) = ψ (∑ i, c i • expandBar φ f i) := by
      simp [expandBar, Fintype.sum_prod_type_right, mul_sum, mul_comm (ψ _), mul_assoc]
    simp only [dual]
    exact ⟨fun h φ l c m ψ n => k .. ▸ h _ ⟨ψ, kills_iff.1 n, c, m, fun _ => rfl⟩ φ l, fun h _ ⟨ψ, n, c, m, q⟩ φ l => funext q ▸ (k ..).trans (h φ l c m ψ (kills_iff.2 n))⟩
  obtain ⟨ev, tm, mem⟩ := exists_evalBar X X
  have q φ i : ev φ (linkBar i f) = expandBar φ f i := by
    obtain ⟨x, rfl⟩ := spread.surjective f
    clear key
    induction x with
    | add _ _ a b => simp only [map_add, a, b]; rfl
    | tmul c x =>
      rw [show c ⊗ₜ[A] x = c • 1 ⊗ₜ x by simp [smul_tmul'], linkBar_spread]; simp only [map_smul, Pi.smul_apply]
      refine congrArg _ ((congrArg (ev φ <| 1 ⊗ₜ ·) (link_apply i x)).trans ?_)
      simp [expandBar, tmul_sum, tm]
  rw [mem_marked, forall₂_congr fun m (_ : m ∈ onward T s) => key m.1 m.2]
  simp only [mem_marked, onward, Set.mem_union, or_imp, forall_and, Set.forall_mem_image, key, baseChangeToQbar_zero pos, bot_le, true_imp_iff, spot, mem, q]
  refine and_congr_right' (and_congr ?_ ?_)
  · exact ⟨fun h => ⟨fun φ i => by simpa [expandBar] using sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 (by simp)),
      fun φ _ m => h m φ⟩, fun h _ m φ => h.2 φ _ m⟩
  · exact ⟨fun h _ m i φ l => by simpa [Pi.single_apply] using h m φ l _ (kills_single pos w i), fun h _ m φ l _ _ => sum_mem fun i _ => Submodule.smul_mem _ _ (h _ m i φ l)⟩

theorem baseChangeToQbar_omega (pos : ∀ k, 0 < u k) (h : E.baseChangeToQbar u d ≤ Ord.marked X u E.word d T) : (E.omega d).baseChangeToQbar u b ≤ Ord.marked X u (d :: E.word) b (onward T s) := by
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun f ⟨m, deg⟩ => ?_)
  simp only [natCast_zsmul] at deg
  rw [Ord.mem_omega] at m
  refine (mem_onward pos).2 ⟨fun i => Submodule.tmul_mem_baseChange_of_mem 1 (deg i), fun φ => h <| Set.mem_of_eq_of_mem (funext fun i => ?_)
    (sum_mem fun q (_ : q ∈ univ) => Submodule.smul_mem _ (φ (1 ⊗ₜ basis X u b q)) (Submodule.subset_span ⟨_, m.1 (dual X u b q), rfl⟩)),
      fun p _ i => Set.mem_of_eq_of_mem (linkBar_spread i (1 ⊗ₜ f)) (mem_spot X u (m.2 i) p)⟩
  have k r : φ (1 ⊗ₜ f r) = _ := (congrArg (φ <| 1 ⊗ₜ ·) (X.O.proj_of_mem (deg r))).symm.trans (sum_dual_bar b φ (f r))
  simpa [expandBar, k, tmul_sum, sum_smul, smul_sum, smul_comm (φ _) (dual X u b _ _)] using sum_comm

theorem finrank_onward (pos : ∀ k, 0 < u k) (sp : E.Splits u d) (h : E.baseChangeToQbar u d ≤ Ord.marked X u E.word d T) :
    (finrank Qbar (Ord.marked X u (d :: E.word) b (onward T s)) : ℝ) ≤ finrank Qbar ((E.omega d).baseChangeToQbar u b) +
      Fintype.card (Word X u E.word) * (finrank Qbar (cutBy (X.prod X) (Sum.elim u u) (b • e.unit u, d • e.unit u) (spot '' s)) - finrank A (thickDiagonalForms X u b d)) +
        Fintype.card (Index X u b) * (finrank Qbar (Ord.marked X u E.word d T) - finrank Qbar (E.baseChangeToQbar u d)) := by
  have := (inferInstance : Jets.Base (X.prod X)).flat
  have := finite_marked (X := X) (u := u) (d :: E.word) b (onward T s)
  have : FiniteDimensional Qbar ((E.omega d).baseChangeToQbar u b) := @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ this (baseChangeToQbar_omega (b := b) (s := s) pos h)
  obtain ⟨F, -, eq, -⟩ := sp
  have amb {x} (m : ∀ i : Word X u (d :: E.word), spread x i ∈ (X.deg (b • e.unit u)).baseChange Qbar) :=
    mem_baseChange_iInf (x := x) .proj (fun _ => X.deg (b • e.unit u)) fun i => Set.mem_of_eq_of_mem (by clear m; induction x <;> simp [*]) (m i)
  rw [← finrank_baseChange_eq (thickDiagonalForms X u b d)]
  refine (finrank_le_of_conditions (fun q => expandBar ((dual X u b q).baseChange Qbar)) _ h fun _ _ m => ((mem_onward pos).1 m).2.1 _).trans (add_le_add
    ((finrank_le_of_conditions (linkBar (d := d)) _ ?_ ?_).trans (add_le_add (Nat.cast_le.2 (@Submodule.finrank_mono _ _ _ _ _ _ _ _ this ?_)) le_rfl)) le_rfl)
  · rw [Submodule.baseChange_eq_span]
    exact Submodule.span_le.2 (Set.image_subset_iff.2 fun x m => ⟨Submodule.tmul_mem_baseChange_of_mem 1 m.1, by simpa [-Prod.exists, -Prod.forall] using fun p _ => mem_spot X u m.2 p⟩)
  · refine fun i => spread.surjective.forall.2 fun x m => have m := (mem_onward pos).1 m.1; ⟨?_, by simpa [-Prod.exists, -Prod.forall] using (m.2.2 · · i)⟩
    rw [linkBar_spread]
    refine (Submodule.span_le (p := .comap ((link X u d i).baseChange Qbar) (((X.prod X).deg (b • e.unit u, d • e.unit u)).baseChange Qbar))).2 (Set.image_subset_iff.2 fun f m => ?_) ((Submodule.baseChange_eq_span Qbar _).le (amb m.1))
    exact Submodule.tmul_mem_baseChange_of_mem (p := (X.prod X).deg _) (1 : Qbar) (link_apply i f ▸ sum_mem fun p _ => tmul_mem ((Submodule.mem_iInf _).1 m (p, i)) (basis X u d p).2)
  refine spread.surjective.forall.2 fun x ⟨⟨m, k⟩, l⟩ => ?_
  simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap] at k l
  have inf (P : Fin 3 → _) (h : ∀ j, x ∈ Submodule.baseChange Qbar (P j)) := mem_baseChange_iInf (x := x) (fun _ => .id) P (by simpa using h)
  have := inf ![_, _, _] <| Fin.cases (amb ((mem_onward pos).1 m).1) <| Fin.cases
    (mem_baseChange_iInf (fun q => expand X u d _ ∘ₗ (dual X u b q).compLeft _) (fun _ => F) fun q => Set.mem_of_eq_of_mem ((LinearEquiv.eq_symm_apply _).2 (by
      clear * -; induction x with | tmul => ext; simp [expandBar, tmul_sum, smul_tmul'] | add _ _ a b => simp only [map_add, a, b]))
        ((Submodule.mem_map_equiv _).1 (E.baseChangeToQbar_eq eq ▸ k q))) <| Fin.cases
    (mem_baseChange_iInf (link X u d) (fun _ => thickDiagonalForms X u b d) fun i => linkBar_spread i x ▸ l i) nofun
  refine (Submodule.span_le (p := .comap spread.toLinearMap ((E.omega d).baseChangeToQbar u b))).2 (Set.image_subset_iff.2 fun f m => ?_) ((Submodule.baseChange_eq_span Qbar _).le this)
  replace m j := (Submodule.mem_iInf _).1 m j
  have deg := (Submodule.mem_iInf _).1 (m 0)
  refine Submodule.subset_span ⟨f, ⟨Ord.mem_omega.2 ⟨fun φ => eq.ge ?_, fun i => ((Submodule.mem_iInf _).1 (m 2) i).2⟩, fun i => natCast_zsmul (e.unit u) b ▸ deg i⟩, rfl⟩
  rw [show φ ∘ f = ∑ q, φ (basis X u b q) • dual X u b q ∘ f from funext fun r => by
    simpa [mul_comm] using congrArg φ ((sum_dual X u b (f r)).trans (X.O.proj_of_mem (deg r))).symm, map_sum]
  exact sum_mem fun q _ => (expand X u d _).map_smul .. ▸ F.smul_mem _ ((Submodule.mem_iInf _).1 (m 1) q)

variable (X)

theorem eventually_fits : ∀ᶠ a in atTop, ∀ d ≥ a, ∀ b ≥ a, ∀ E : Ord X, ∀ ε > 0, ∃ η > 0, ∃ s : Finset S.Spot, ∀ᶠ u in atTop, ∀ T,
    E.Splits u (d : ℕ) → E.Fits u d T η → (E.omega d).Fits u b (onward T s) ε := (eventually_spots X).mono fun a h d hd b hb E ε ε0 => by
  obtain ⟨C, C0, l₁⟩ := Fibre.exists_card_word X E.word
  obtain ⟨D, D0, l₂⟩ := Fibre.exists_card_word X [b]
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt ε0 (C + D)
  refine ⟨η, η0, (h b hb d hd η η0).imp fun s h => (h.and (eventually_ge_atTop 1)).mono fun u ⟨h, pos⟩ T sp f => ⟨baseChangeToQbar_omega pos f.1, (finrank_onward pos sp f.1).trans ?_⟩⟩
  have := Fibre.vol_pos pos
  grw [sub_le_iff_le_add'.2 h, sub_le_iff_le_add'.2 f.2, l₁ u pos, show Fintype.card (Index X u b) ≤ D * S.vol (u ·) by simpa using l₂ u pos, ← lt]
  exact le_of_eq (by rw [show (E.omega d).word.length = E.word.length + 1 from rfl]; ring)

theorem eventually_cut : ∀ᶠ a in atTop, ∀ s, (∀ k, 0 < s k) → ∀ E : Ord X, E.Regular s a → E.Cut s a → ∀ d ≥ a, (E.omega d).Cut s a :=
  (eventually_fits X).mono fun a h s pos E r c d hd b hb ε p => by
    obtain ⟨η, p, S, h⟩ := h d hd b hb E ε p
    obtain ⟨T, f, c⟩ := c d hd η p
    refine ⟨onward T S, (f.image _).union (Set.toFinite _), ?_⟩
    filter_upwards [c, eventually_gt_atTop 0, (tendsto_atTop (m := fun n : ℕ => n • s)).2 (fun u => eventually_all.2 fun k => (eventually_ge_atTop (u k)).mono fun _ l =>
      l.trans (Nat.le_mul_of_pos_right _ (pos k))) h] with n c p h using h T (Ord.splits_of (r n p d (by omega)).1) c

def turned (σ : S.ι → Qbar →+* Qbar) (T : Set (S.Mark × (ℕ → S.Mark))) := Prod.map (Blocks.Mark.turn σ) (Blocks.Mark.turn σ ∘ ·) '' T

theorem eventually_fits_word : ∀ᶠ a in atTop, ∀ (v : List ℕ) (b), (∀ d ∈ b :: v, a ≤ d) → ∀ ε > 0, ∃ T : Set _, T.Finite ∧ (∀ᶠ u in atTop, (Ord.ofWord X v).Fits u b T ε) ∧
    ∀ u σ, (∀ k, 0 < u k) → (Ord.ofWord X v).baseChangeToQbar u b ≤ Ord.marked X u _ b (turned σ T) := by
  filter_upwards [eventually_fits X, Fibre.eventually_sound X] with a h sound v
  induction v with intro b l ε p
  | nil =>
    refine ⟨∅, by simp, (eventually_ge_atTop 1).mono fun u pos => ?_, fun u σ _ => by rw [turned, Set.image_empty]; exact (baseChangeToQbar_nil u b).le⟩
    have := Fibre.vol_pos pos
    rw [Ord.Fits, baseChangeToQbar_nil]; exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  | cons d v ih =>
    rw [List.forall_mem_cons] at l
    obtain ⟨η, p, s, h⟩ := h d (l.2 d (by simp)) b l.1 (.ofWord X v) ε p
    obtain ⟨T, f, c, le⟩ := ih d l.2 η p
    refine ⟨onward T s, (f.image _).union (Set.toFinite _), ?_, fun u σ pos => (baseChangeToQbar_omega (s := .univ) pos (le u σ pos)).trans (inf_le_inf_left _ (biInf_mono ?_))⟩
    · filter_upwards [h, c, eventually_ge_atTop 1] with u h c pos
      exact h T (one_smul ℕ u ▸ Ord.splits_of ((sound u pos v fun _ m => l.2 _ (.tail _ m)).1 1 one_pos d (Nat.cast_le.2 (l.2 d (by simp)))).1) c
    have z : Blocks.Mark.zero.turn σ = .zero := funext fun _ => by simp [Blocks.Mark.turn, Blocks.Mark.zero]
    rintro _ ⟨_, ⟨m, k, rfl⟩ | ⟨p, -, rfl⟩, rfl⟩
    · exact .inl ⟨_, ⟨m, k, rfl⟩, Prod.ext z.symm (funext (Nat.rec rfl fun _ _ => rfl))⟩
    · obtain ⟨q, k⟩ := spot_turn σ p
      exact .inr ⟨q, trivial, Prod.ext (funext fun i => congrFun k.symm (.inl i)) (funext (Nat.rec (funext fun i => congrFun k.symm (.inr i)) fun _ _ => z.symm))⟩

end GaussianVarieties.Contract
