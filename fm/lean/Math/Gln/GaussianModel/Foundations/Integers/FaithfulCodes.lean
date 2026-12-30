import Gln.GaussianModel.Foundations.Integers.Algebraic
import Gln.GaussianModel.Foundations.Integers.Chebotarev
import Gln.GaussianModel.Foundations.Integers.Periods
import Gln.GaussianModel.Foundations.Integers.PrimitiveElement

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places Set
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {F Ω : SubField L}

theorem prod_mem_iff {X : L.Sub ι} {Y : L.Sub κ} : F (X.prod Y) ↔ F X ∧ F Y :=
  ⟨fun h => ⟨by convert F.comap (f := .inl) h; ext; simp, by convert F.comap (f := .inr) h; ext; simp⟩, fun h => F.prod h.1 h.2⟩

theorem prod_eq_prod {X X' : L.Sub ι} {Y Y' : L.Sub κ} : X.prod Y = X'.prod Y' ↔ X = X' ∧ Y = Y' := by
  rw [← dist_eq_zero, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero]

theorem fieldOf_prod {I : Type} (A : I → L.Sub ι) (B : I → L.Sub κ) : (fieldOf fun z => (A z).prod (B z)) = fieldOf A ⊔ fieldOf B :=
  eq_of_forall_ge_iff fun F => by simp only [sup_le_iff, fieldOf_le, prod_mem_iff, forall_and]; tauto

variable [Sheaves L] [Places L] [HasCopies L] [Theory] [ThetaPeriods] [HasFrobenius]

theorem Classes.IsCode.tendsto_full {θ : Classes Θ.primes Z} {A : Z → L.Sub ι} (h : θ.IsCode A) (full : θ.Full) :
    Tendsto (fun x : PrimePlace L => dist (val x.2 (A 1)) (val x.2 (A (θ.cls x)⁻¹))) (most Θ.primes) (𝓝 0) := by
  simpa using (h.tendsto_val 1).mono_left (le_inf le_rfl (le_principal_iff.2 (most_iff.1 full)))

theorem Cover.mem_of_split [Finite Z.ker] (N : Cover Θ Z) {B : L.Sub ι} (m : N.field B)
    (h : Tendsto (fun x : PrimePlace L => dist (val x.2 B) (val x.2 (N.act (Z.real (-Real.log x.1)) B))) (most Θ.primes) (𝓝 0)) : Θ.field B := by
  let H : Subgroup Z.ker := .ofDiv {g | N.act g B = B} ⟨1, N.act.one_apply m⟩ fun a (ha : _ = _) b (hb : _ = _) =>
    show N.act (a * b.1⁻¹) B = B by rw [N.act.mul_apply _ _ m, ha.trans hb.symm]; simp [m]
  have lie : Z.Lie := lie_iff.2 ⟨{1}, by simp, fun S s => S.eq_bot_iff_forall.2 s⟩
  have split (g : Z.ker) : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → Z.phase u = g → g ∈ H := by
    by_cases k : g ∈ H; · simp [k]
    have d := half_pos (dist_pos.2 (Ne.symm k : B ≠ N.act g B))
    filter_upwards [most_le_likely (N.dist_period m d), h.eventually_lt_const d] with x h l u per pos e
    have := h u per _ (Z.pos_phase u)
    rw [← Z.phase_apply, e, pos] at this; linarith
  suffices H = ⊤ from N.fixed m fun g p => this.ge (x := ⟨g, p⟩) trivial
  refine eq_top_of_isConj fun g => ?_
  obtain ⟨δ, d, disc⟩ := Metric.mem_uniformity_dist.1 (DiscreteUniformity.relId_mem_uniformity (X := Z.ker))
  obtain ⟨r, r0, near⟩ := Metric.uniformContinuous_iff.1 (uniformContinuous_of_continuousAt_one Z.phase Z.continuous_phase.continuousAt) δ d
  obtain ⟨t, u, w, q, c, l⟩ := (N.dense_periods lie (Q := fun u => ⟨_, Z.pos_phase u⟩ ∈ H)
    ((eventually_all.2 split).mono fun x h u per pos => h _ u per pos rfl) g r0).exists
  let ph : Z →* Z.ker := Z.phase.codRestrict _ Z.pos_phase
  have e : ph u = ph w := disc (show dist (Z.phase u) (Z.phase w) < δ by simpa [Flow.phase_apply _ (Z.real _), ← Z.real_add] using near l)
  exact ⟨ph u, q, e ▸ (show ph g = g from Subtype.ext (show Z.phase g = g by simp [Flow.phase_apply, Z.mem_ker.1 g.2])) ▸ (ph.map_isConj c).symm⟩

variable [PrimeNumbers] [CodeSymmetries] [LowTwists] [Rigidity] [Interpolation] [RationalDivisors] [FinitenessCriterion]

namespace Classes.IsCode
variable {θ : Classes Θ.primes Z} {A : Z → L.Sub ι} (h : θ.IsCode A) (ne : ∃ z, ¬Neutral (A z))
include h ne

theorem exists_above (cl : IsClosure Θ.field Ω) : ∃ (Z' : Flow) (i : Z' →ₜ* Z) (M : Above Θ Z'), M.field = fieldOf A ∧ fieldOf A ≤ Ω ∧
    (∀ u, Z.pos (i u) = Z'.pos u) ∧ (∀ u z, M.act u (A z) = A (z * i u)) ∧ (θ.Full → M.act.fixed = Θ.field) := by
  obtain ⟨Z', i, ρ, θ', -, pos, -, act, given, -, -, code⟩ := CodeSymmetries.out θ (h.sum θ.isCode_theta)
  obtain ⟨lA, lΘ⟩ := sup_le_iff.1 (fieldOf_prod A fun z => Θ.A (Z.pos z)).ge
  generalize hM : (fieldOf fun z => (A z).prod (Θ.A (Z.pos z))) = M at ρ act code lA lΘ
  have a z := lA (fieldOf_self A z)
  have t s : M (Θ.A s) := by simpa using lΘ (fieldOf_self _ (Z.real s))
  simp only [PHom.map_prod _ (a _) (t _), prod_eq_prod, forall_and] at act
  let U : Above Θ Z' := ⟨M, ρ, fieldOf_le.2 ⟨ρ.constants_le, t⟩, fun u s => by simpa [pos] using act.2 u (Z.real s)⟩
  let F : Above Θ .line := ⟨ρ.fixed, ρ.flow, U.le_fixed, fun u s => (U.act_theta _ s).trans (by simp)⟩
  have flow (κ : Type) [Finite κ] (B : L.Sub κ) (m : F.field B) : θ'.toLine.IsCode (F.act · B) :=
    (code _ B (ρ.fixed_le m)).of_pos (θ := θ') (θ' := θ'.toLine) rfl rfl fun z z' e => (ρ.apply_of_fixed z m).trans (e ▸ rfl)
  obtain ⟨condA, condB⟩ := Interpolation.out F θ'.toLine flow
  obtain ⟨Z₁, N, _, le⟩ := (FinitenessCriterion.out F.le (hasPackings Θ.constants_le) (rich F.act.constants_le).swaps condA condB).exists_cover cl
  have lt : constants L < fieldOf A ⊓ ρ.fixed ∧ ∀ ⦃κ : Type⦄ [Finite κ] (u) ⦃X : L.Sub κ⦄, fieldOf A X → fieldOf A (ρ u X) := by
    have stable ⦃κ : Type⦄ [Finite κ] u ⦃X : L.Sub κ⦄ (m : fieldOf A X) : fieldOf A (ρ u X) :=
      (fieldOf_le (F := into (ρ u) (fieldOf A)) |>.2 ⟨fun _ _ X n => by simp [ρ.const u n, ρ.constants_le n, constants_le_fieldOf A n], by simp [a, act.1]⟩ m).2
    refine ⟨(le_inf (constants_le_fieldOf A) F.act.constants_le).lt_of_not_ge fun k => ne.elim fun z n => n ?_, stable⟩
    refine (ρ.restrict (constants_le_fieldOf A) lA stable).neutral_of_fixed (fun _ _ X m => ?_) (fieldOf_self A z) (code _ _ (a z)).cheap
    rw [Acts.fixed_apply] at m
    exact k ⟨m.1, ρ.fixed_apply.2 ⟨lA m.1, m.2⟩⟩
  have k : Θ.field ≤ fieldOf A := inf_le_left.trans' <| N.theta_le cl lt.1 (inf_le_right.trans le) fun κ _ s X m =>
    (N.flow_eq F le m.2 (Flow.line.real s)) ▸ ⟨lt.2 _ m.1, F.act.mem _ m.2⟩
  refine ⟨Z', i, U, le_antisymm (hM.ge.trans (fieldOf_le.2 ⟨constants_le_fieldOf A, fun z => prod_mem_iff.2 ⟨by simp, k (Θ.mem _)⟩⟩)) lA,
    lA.trans (le_closure_of_galois (isClosure_of_le cl F.le (le.trans (le_closure_of_galois cl N.isGaloisExt))) ρ.isGaloisExt), pos, act.1,
    fun full => le_antisymm ?_ F.le⟩
  refine fun κ _ B m => N.mem_of_split (le m) ?_
  have := (flow _ B m).tendsto_full (show HoldsForMostPlaces _ (· ∈ θ'.given) from given ▸ full)
  simpa [N.flow_eq F le m, le m, pos_cls] using this

theorem isGaloisExt (full : θ.Full) : IsGaloisExt Θ.field (fieldOf A) := by
  obtain ⟨Ω, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨_, _, M, e, -, -, -, k⟩ := h.exists_above ne cl
  exact e ▸ k full ▸ M.act.isGaloisExt

theorem exists_cover (full : θ.Full) (faithful : Faithful A) : ∃ (Z' : Flow) (i : Z' →ₜ* Z) (N : Cover Θ Z'), Function.Injective i ∧
    (∀ u, Z.pos (i u) = Z'.pos u) ∧ range i = symmetries A ∧ N.field = fieldOf A ∧ (∀ u z, N.act u (A z) = A (z * i u)) ∧
      ∀ ε > 0, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1 → dist (i u) (θ.cls x) ≤ ε := by
  obtain ⟨Ω, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨Z₁, j, M, e, le, pos₁, act₁, fixed⟩ := h.exists_above ne cl
  obtain ⟨Z', i, ρ, θ', inj, pos, sym, act, given, -, near, code⟩ := CodeSymmetries.out θ h
  have k := M.le.trans e.le
  have t s := k (Θ.mem s)
  have lift u : ∃ u', Z'.pos u' = Z₁.pos u ∧ ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, fieldOf A X → ρ u' X = M.act u X := by
    obtain ⟨u', h⟩ := sym.ge ⟨(M.act u).restrict e.ge, fun _ _ _ => M.act.const u, act₁ u⟩
    exact ⟨u', by rw [← pos, h, pos₁], fieldOf_ext _ _ le_rfl e.ge (fun n => by simp [n]) (by simp [act, act₁, h])⟩
  have fix := compact_fixes cl (fun g : Z'.ker => ρ g) k (fun _ _ _ _ => ρ.const _) (fun _ s => le (ρ.mem _ (t s))) (fun _ _ => ρ.mul_apply _ _ (t 0))
    ((ρ.continuous (t 0)).comp continuous_subtype_val)
  let N : Cover Θ Z' := ⟨⟨_, ρ, k, fun u s => by
      obtain ⟨u', p, e⟩ := lift (Z₁.real (Z'.pos u))
      conv_lhs => rw [← inv_mul_cancel_right u u', ρ.mul_apply _ _ (t s), fix ⟨u * u'⁻¹, by simp [p]⟩, e (t s), M.act_theta, Z₁.pos_real]⟩,
    fun g p h => (injective_iff_map_eq_one i).1 inj _ (faithful _ (by rwa [pos]) fun z => (act g z).symm.trans (h _ _ (fieldOf_self A z))),
    fun m h => (fixed full).le (M.act.fixed_apply.2 ⟨e.ge m, fun g p => let ⟨u, q, e⟩ := lift g; (e m).symm.trans (h u (q.trans p))⟩)⟩
  refine ⟨Z', i, N, inj, pos, sym, rfl, act, fun ε p => ?_⟩
  obtain ⟨B, b, -, prim⟩ := N.exists_primitive
  have lim := (code _ B b).tendsto_full (show HoldsForMostPlaces _ (· ∈ θ'.given) from given ▸ full)
  rw [ρ.one_apply b] at lim
  filter_upwards [most_iff.1 full, most_iff.1 (near _ (half_pos p)),
    N.asymptotic b prim most_le_likely lim (Metric.tendsto_nhds.1 ((map_continuous i).tendsto 1) _ (half_pos p))] with x m near h u per e
  have : dist (i ((θ'.cls x)⁻¹ * u)) (i 1) < ε / 2 := h u per (e.trans (θ'.pos_cls x).symm)
  rw [← dist_mul_left (i (θ'.cls x)), ← map_mul, ← map_mul, mul_inv_cancel_left, mul_one] at this
  linarith [near m, dist_triangle (i u) (i (θ'.cls x)) (θ.cls x)]

theorem le_of_faithful (full : θ.Full) (faithful : Faithful A) {B : Z → L.Sub κ} (b : θ.IsCode B) : fieldOf B ≤ fieldOf A := by
  obtain ⟨Ω, cl⟩ := LowTwists.closure Θ Θ.cover.toAbove
  obtain ⟨_, _, M, k, -⟩ := h.exists_above ne cl
  obtain ⟨Z', i, N, inj, pos, -, e, act, -⟩ := (h.sum b).exists_cover (ne.imp fun z => mt fun n => ((prod_mem_iff (F := constants L)).1 n).1) full
    fun g p e => faithful g p fun z => (prod_eq_prod.1 (e z)).1
  obtain ⟨lA, lB⟩ := sup_le_iff.1 (e.trans (fieldOf_prod A B)).ge
  simp only [PHom.map_prod _ (lA (fieldOf_self A _)) (lB (fieldOf_self B _)), prod_eq_prod] at act
  refine fun _ _ X m => N.facts.intermediate (M.le.trans k.le) lA (lB m) fun g h => ?_
  rw [N.galExt_apply, (injective_iff_map_eq_one i).1 inj g (faithful _ ((pos _).trans g.2) fun z => (act g z).1.symm.trans (h _ _ (fieldOf_self A z))),
    N.act.one_apply (lB m)]

end Classes.IsCode
end GaussianFoundations.Integers
