import Gln.GaussianModel.Foundations.Statement.Codes
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Classes.Extension
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Galois

def Flow.line : Flow where
  carrier := Multiplicative ℝ
  pos := Multiplicative.toAdd
  pos_mul _ _ := rfl
  abs_pos_sub_le _ _ := le_rfl
  isCompact_ker := isCompact_singleton (x := 1)
  real := .ofAdd
  real_add _ _ := rfl
  pos_real _ := rfl
  real_comm _ _ := mul_comm ..
  dist_real _ _ := rfl

namespace Flow.line
instance : IsMulCommutative line := ⟨⟨mul_comm (G := Multiplicative ℝ)⟩⟩
@[simp] theorem real_pos (z : line) : line.real (line.pos z) = z := rfl
@[ext] theorem ext {z z' : line} (h : line.pos z = line.pos z') : z = z' := h
theorem dist_eq (z z' : line) : dist z z' = |line.pos z - line.pos z'| := rfl

theorem lie : line.Lie := ⟨Metric.ball 1 1, Metric.ball_mem_nhds _ one_pos, fun S h => S.eq_bot_iff_forall.2 fun z m => by
  by_contra ne
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_pos.2 (mt (ext (z' := 1)) ne)) 1
  exact l.not_gt (by simpa [dist_eq] using h (S.pow_mem m n))⟩
end Flow.line

def Flow.toLine (Z : Flow) : Z.Hom .line := ⟨⟨Z.posHom, Z.continuous_pos⟩, fun t => ⟨_, Z.pos_real t⟩, fun _ => rfl, Z.pos_real⟩

def Flow.ofLine (Z : Flow) : Flow.line →ₜ* Z := ⟨Z.realHom, Z.continuous_real⟩

theorem Flow.toLine_apply {Z : Flow} (z : Z) : Z.toLine z = line.real (Z.pos z) := rfl
@[simp] theorem Flow.ofLine_apply (Z : Flow) (t) : Z.ofLine t = Z.real (line.pos t) := rfl

namespace Integers
variable {ι : Type} [Finite ι] {Z Z' : Flow} {I : Type}

section
variable {Ω Ω' : Lin} [Sited Ω] [Sited Ω'] {F N : SubField Ω} {X : Ω.Sub ι}

def agree (σ : PartialFieldEmb F Ω') (τ : PartialFieldEmb N Ω') : SubField Ω where
  __ := σ.toPHom.equalizer τ.toPHom
  closed ι _ := ((F.closed ι).inter (N.closed ι)).isClosed_eq (σ.continuousOn.mono Set.inter_subset_left) (τ.continuousOn.mono Set.inter_subset_right)
  perm_mem g X h := ⟨⟨F.perm_mem g h.1.1, N.perm_mem g h.1.2⟩, (σ.map_perm g h.1.1).trans ((congrArg _ h.2).trans (τ.map_perm g h.1.2).symm)⟩

def into (σ : PartialFieldEmb F Ω') (N : SubField Ω') : SubField Ω :=
  ⟨σ.toPHom.preimage N.toClass, σ.closed_preimage F.closed N.closed, fun g _ h => ⟨F.perm_mem g h.1, by simpa [σ.map_perm g h.1] using h.2⟩⟩

@[simp] theorem agree_apply {σ : PartialFieldEmb F Ω'} {τ : PartialFieldEmb N Ω'} : agree σ τ X ↔ (F X ∧ N X) ∧ σ X = τ X := .rfl
@[simp] theorem into_apply {σ : PartialFieldEmb F Ω'} {N : SubField Ω'} : into σ N X ↔ F X ∧ N (σ X) := .rfl
end

variable {L L' : Lin} [World L] {F N : SubField L} {X Y : L.Sub ι} {A : I → L.Sub ι}

def _root_.GaussianFoundations.Ext.toFieldEmbedding [World L'] (φ : Ext L L') : SitedFieldEmbedding L L' := ⟨φ.toEmb, φ.map_perm⟩
@[simp] theorem _root_.GaussianFoundations.Ext.femb_apply_eq_ext_apply [World L'] (φ : Ext L L') : φ.toFieldEmbedding X = φ X := rfl

@[simp] theorem constants_apply : constants L X ↔ Neutral X := .rfl
theorem constants_le_fieldOf (A : I → L.Sub ι) : constants L ≤ fieldOf A := le_sup_left
@[simp] theorem fieldOf_self (A : I → L.Sub ι) (z) : fieldOf A (A z) := SubField.sup_right (SubField.mem_iSup z (by simp))
theorem fieldOf_le : fieldOf A ≤ F ↔ constants L ≤ F ∧ ∀ z, F (A z) := by simp [fieldOf]

theorem hasPackings (h : constants L ≤ F) : F.HasPackings := fun ι _ _ => (World.exists_packing (L := L) ι).imp fun _ k => ⟨k.1, h k.2⟩
theorem ample (h : constants L ≤ F) : F.toClass.Ample := ⟨⟨F.closed, F.perm_mem⟩, hasPackings h⟩
theorem rich [HasCopies L] (h : constants L ≤ F) : F.Rich := .of_hasSwaps (hasPackings le_rfl) HasCopies.swaps h

theorem fieldOf_toClass (A : I → L.Sub ι) : (fieldOf A).toClass = Neutral.span fun p : Equiv.Perm Site × I => perm p.1 (A p.2) := by
  set P := Neutral.span fun p : Equiv.Perm Site × I => perm p.1 (A p.2)
  have gen g z : P (perm g (A z)) := Class.span_self _ (fun p : Equiv.Perm Site × I => perm p.1 (A p.2)) (g, z)
  have h g : P ≤ P.preimage (perm g).toHom := (Class.Closed.preimage (Class.closed_span _ _) (perm g)).span_le.2
    ⟨fun _ _ _ h => Class.le_span _ _ ((neutral_perm g).2 h), fun p => by simpa [perm_mul] using gen (g * p.1) p.2⟩
  exact le_antisymm (fieldOf_le (F := ⟨P, Class.closed_span _ _, fun g _ m => h g m⟩) |>.2 ⟨Class.le_span _ _, fun z => by simpa using gen 1 z⟩)
    ((fieldOf A).closed.span_le.2 ⟨constants_le_fieldOf A, by simp⟩)

theorem fieldOf_ext [Sited L'] (σ : PartialFieldEmb F L') (τ : PartialFieldEmb N L') (hF : fieldOf A ≤ F) (hN : fieldOf A ≤ N)
    (const : ∀ {κ : Type} [Finite κ] {X : L.Sub κ}, Neutral X → σ X = τ X) (gen : ∀ z, σ (A z) = τ (A z))
    {κ : Type} [Finite κ] {X : L.Sub κ} (h : fieldOf A X) : σ X = τ X :=
  (fieldOf_le (F := agree σ τ) |>.2 ⟨fun _ _ _ n => ⟨⟨hF (constants_le_fieldOf A n), hN (constants_le_fieldOf A n)⟩, const n⟩,
    fun z => ⟨⟨hF (by simp), hN (by simp)⟩, gen z⟩⟩ h).2

namespace Acts
variable (ρ : Acts Z F) {u : Z}
attribute [simp] mem one_apply const

@[simp] theorem apply_apply (u u') (h : F X) : ρ u' (ρ u X) = ρ (u * u') X := (ρ.mul_apply u u' h).symm
theorem on {S} (u) (h : F X) : On S X → On S (ρ u X) := fun ⟨T, s, c, e⟩ => ⟨T, s, c, fun g k => by rw [← (ρ u).map_perm g h, e g k]⟩

theorem dist_mul (h : F X) (h' : F Y) (z z' u : Z) : dist (ρ (z * u) X) (ρ (z' * u) Y) = dist (ρ z X) (ρ z' Y) := by
  rw [ρ.mul_apply _ _ h, ρ.mul_apply _ _ h', (ρ u).dist_eq (ρ.mem _ h) (ρ.mem _ h')]

theorem tendsto_one (h : F X) : Tendsto (fun u => ρ u X) (𝓝 1) (𝓝 X) := by simpa [h] using (ρ.continuous h).tendsto 1

theorem uniformContinuous (h : F X) : UniformContinuous fun u => ρ u X := Metric.uniformContinuous_iff.2 fun ε e => by
  obtain ⟨δ, d, k⟩ := Metric.tendsto_nhds_nhds.1 (ρ.tendsto_one h) ε e
  refine ⟨δ, d, fun a b l => ?_⟩
  rw [← ρ.dist_mul h h a b b⁻¹, mul_inv_cancel, ρ.one_apply h]
  exact k (by rwa [← dist_mul_right _ _ b, inv_mul_cancel_right, one_mul])

def comp (f : Z' →ₜ* Z) : Acts Z' F :=
  ⟨fun u => ρ (f u), ρ.constants_le, fun _ => ρ.mem _, by simp +contextual, by simp +contextual, fun h => (ρ.continuous h).comp f.continuous,
    fun _ => ρ.const _⟩

def restrict (k : constants L ≤ N) (l : N ≤ F) (m : ∀ ⦃ι : Type⦄ [Finite ι] (u) ⦃X : L.Sub ι⦄, N X → N (ρ u X)) : Acts Z N :=
  ⟨fun u => (ρ u).restrict l, k, fun u _ h => m u h, fun h => ρ.one_apply (l h), fun _ _ _ h => ρ.mul_apply _ _ (l h), fun h => ρ.continuous (l h),
    fun _ => ρ.const _⟩

def fixed : SubField L := ⨅ g : Z.ker, agree (ρ g) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)

@[simp] theorem comp_apply (f : Z' →ₜ* Z) (u) : ρ.comp f u = ρ (f u) := rfl
@[simp] theorem restrict_apply (k : constants L ≤ N) (l m) : ρ.restrict k l m u X = ρ u X := rfl

theorem fixed_apply : ρ.fixed X ↔ F X ∧ ∀ g, Z.pos g = 0 → ρ g X = X := by
  simp only [fixed, SubField.iInf_apply, agree_apply, forall_and, forall_const]; simp

theorem fixed_le : ρ.fixed ≤ F := fun _ _ _ h => (ρ.fixed_apply.1 h).1

def flow : Acts .line ρ.fixed := (ρ.comp Z.ofLine).restrict (fun _ _ _ n => ρ.fixed_apply.2 ⟨ρ.constants_le n, fun g _ => ρ.const g n⟩)
  ρ.fixed_le fun _ _ u X h => by
    obtain ⟨m, e⟩ := ρ.fixed_apply.1 h
    exact ρ.fixed_apply.2 ⟨ρ.mem _ m, fun g p => by simp only [comp_apply, Z.ofLine_apply]; rw [ρ.apply_apply _ _ m, Z.real_comm, ρ.mul_apply _ _ m, e g p]⟩

theorem flow_apply (t) : ρ.flow t X = ρ (Z.real (Flow.line.pos t)) X := rfl

theorem apply_of_fixed (u) (h : ρ.fixed X) : ρ u X = ρ (Z.real (Z.pos u)) X := by
  obtain ⟨m, e⟩ := ρ.fixed_apply.1 h
  conv_lhs => rw [← Z.real_mul_phase u, Z.real_comm, ρ.mul_apply _ _ m, e _ (by simp)]

def galExt (faithful : ∀ g, Z.pos g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), F X → ρ g X = X) → g = 1) (e : ρ.fixed = N) :
    GalExt N F Z.ker :=
  ⟨fun g => ρ g, fun _ => ρ.mem _, ρ.one_apply, fun _ _ => ρ.mul_apply _ _, fun h => (ρ.continuous h).comp continuous_subtype_val,
    fun g h => Subtype.ext (faithful g g.2 h), by simp [← e, fixed_apply]⟩

end Acts

theorem mem_symmetries {A : Z → L.Sub ι} {u : Z} (h : ∀ (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × ι)), Neutral K →
    rk ((pi fun k => perm (g k) (A (z k * u))) ⊓ K) = rk ((pi fun k => perm (g k) (A (z k))) ⊓ K)) : u ∈ symmetries A := by
  have s : SameRanks (.id (Neutral : Class L)) (fun p : Equiv.Perm Site × Z => perm p.1 (A p.2)) fun p => perm p.1 (A (p.2 * u)) :=
    .of_pi fun n g => h n _ _
  have e := fieldOf_toClass A
  have gen g z : s.extend (perm g (A z)) = perm g (A (z * u)) := s.extend_gen (g, z)
  refine ⟨⟨s.extend.restrict e.le, fun g X m => ?_⟩, fun _ _ _ n => s.extend_const n, fun z => by simpa using gen 1 z⟩
  refine PartialRankEmbedding.ext_span (s.extend.comp ((perm g).toPartialRankEmbedding _) fun _ _ _ m => e.le ((fieldOf A).perm_mem g (e.ge m))) ((perm g).compPEmb s.extend)
    (fun X n => by simp [n]) (fun p => by simp [← perm_mul, gen]) (e.le m)

theorem exists_acts {A : Z → L.Sub ι} (c : Continuous A) (i : Z' →ₜ* Z) (h : ∀ u, i u ∈ symmetries A) :
    ∃ ρ : Acts Z' (fieldOf A), ∀ u z, ρ u (A z) = A (z * i u) := by
  choose τ const gen using h
  have k := constants_le_fieldOf A
  have mem u ⦃κ : Type⦄ [Finite κ] ⦃X : L.Sub κ⦄ (m : fieldOf A X) : fieldOf A (τ u X) :=
    (fieldOf_le (F := into (τ u) (fieldOf A)) |>.2 ⟨fun _ _ X n => by simp [const u _ X n, k n], by simp [gen]⟩ m).2
  have e := fieldOf_toClass A
  refine ⟨⟨τ, k, fun u _ m => mem u m, fieldOf_ext _ ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤) le_rfl le_top (const _ _ _) (by simp [gen]),
    fun u u' _ => fieldOf_ext _ ((τ u').comp (τ u) (mem u)) le_rfl le_rfl (fun n => by simp [const _ _ _ n]) (by simp [gen, mul_assoc]),
    fun m => ?_, fun u => const u _ _⟩, gen⟩
  refine PartialRankEmbedding.continuous_span (fun u => (τ u).toPartialRankEmbedding.restrict e.ge) (fun X n => by simpa [const _ _ _ n] using continuous_const) (fun p => ?_) (e.le m)
  simp only [PartialRankEmbedding.restrict_apply, fun u => (τ u).map_perm p.1 (fieldOf_self A p.2), gen]; fun_prop

namespace Theta
variable (Θ : Theta L)
theorem constants_le : constants L ≤ Θ.field := constants_le_fieldOf _
@[simp] theorem mem (t) : Θ.field (Θ.A t) := fieldOf_self _ _
end Theta

variable {Θ : Theta L}

theorem Above.apply_eq (N : Above Θ Z) (N' : Above Θ Z') {u u'} (e : Z.pos u = Z'.pos u') (h : Θ.field X) : N.act u X = N'.act u' X :=
  fieldOf_ext _ _ N.le N'.le (fun n => by simp [n]) (by simp [Above.act_theta, e]) h

theorem Above.apply_mem (N : Above Θ Z) (u) (h : Θ.field X) : Θ.field (N.act u X) :=
  (fieldOf_le (F := into (N.act u) Θ.field) |>.2 ⟨fun _ _ X n => by simp [N.act.constants_le n, N.act.const u n, Θ.constants_le n],
    fun t => ⟨N.le (Θ.mem t), by simp [N.act_theta]⟩⟩ h).2

theorem Above.le_fixed (N : Above Θ Z) : Θ.field ≤ N.act.fixed := fun _ _ _ h =>
  N.act.fixed_apply.2 ⟨N.le h, fun _ p => (N.apply_eq N (p.trans Z.pos_one.symm) h).trans (N.act.one_apply (N.le h))⟩

theorem Cover.fixed_eq (N : Cover Θ Z) : N.act.fixed = Θ.field := le_antisymm (by intro _ _ _ h; exact (N.act.fixed_apply.1 h).elim N.fixed) N.le_fixed

def Cover.galExt (N : Cover Θ Z) : GalExt Θ.field N.field Z.ker := N.act.galExt N.faithful N.fixed_eq

@[simp] theorem Cover.galExt_apply (N : Cover Θ Z) (g) : N.galExt g = N.act g := rfl

end Integers
end GaussianFoundations
