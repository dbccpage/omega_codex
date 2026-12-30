import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.LosTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.FrameIdentification

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Bridge
open GaussianFoundations GaussianFoundations.Laurent Submodule Topology
open QuaternionForms (Gauge)
open Grand.Variety (late emb Consts Serves)
open scoped ENNReal
variable {I Ω Λ M M' K F : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [OpField K] [OpField F] [Consts K F]

theorem map_eq_of_ker (G : Gauge Λ) (f : M →ₗ[Λ] M') {A B C : Submodule Λ M} (a : G A C = 0) (b : G B C = 0) (h : G (C ⊓ f.ker) ⊥ = 0) : G (A.map f) (B.map f) = G A B := by
  refine (G.map_le ..).antisymm ((G.triangle _ (A ⊓ (B ⊔ f.ker)) _).trans ?_)
  have : G ((A ⊔ B) ⊓ f.ker) ⊥ = 0 := G.zero_trans (bot_unique (by grw [G.inf_inf, G.sup_le_add]; simp [a, b])) h
  grw [G.self_inf, G.map_map, show A ⊓ (B ⊔ f.ker) ≤ (A ⊔ B) ⊓ f.ker ⊔ B by rw [inf_sup_assoc_of_le _ le_sup_right, sup_comm f.ker]; exact inf_le_inf_right _ le_sup_left,
    G.sup_self, G.anti_right (X := _ ⊓ _) bot_le, this, add_zero]

variable (K) in
theorem share_le [Serves K F] (G : Gauge Λ) (φ : F →+* Module.End Λ M) {A : Submodule Λ M} (full : ∀ c, ∀ ξ ∈ A, φ (emb K F c) ξ ∈ A) (y : F) :
    G (A ⊓ (φ y).range) ⊥ ≤ .ofReal ‖y‖ * G A ⊥ := by
  obtain ⟨w, e⟩ := OpField.regular y
  obtain ⟨c, l, u⟩ := Grand.Variety.exists_isUnit_add K (1 - y * w)
  rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e, sub_sub_cancel] at l
  obtain rfl | ne := eq_or_ne y 0; · simp
  by_cases fin : G A ⊥ = ∞; · simp [fin, ne]
  rw [← G.map_eq ((Module.End.isUnit_iff _).1 (u.map φ)).1, Submodule.map_bot]
  refine (G.mono_left ?_).trans ((gauge_corner (φ.comp (emb K F).toRingHom) full (by simp) fin c).trans_le (by gcongr))
  rintro _ ⟨_, ⟨m, ξ, rfl⟩, rfl⟩
  exact ⟨_, m, show (φ (emb K F c) * φ y) ξ = (φ _ * φ y) ξ by rw [← map_mul, ← map_mul, add_mul, sub_mul, e, one_mul, sub_self, zero_add]⟩

variable {S V V' : I → Type} [∀ q, Ring (S q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (S q) (V q)] [∀ q, AddCommGroup (V' q)] [∀ q, Module (S q) (V' q)] (T : Limit S)

namespace Limit
theorem map_mem {g : ∀ q, V q →ₗ[S q] V' q} {X : ∀ q, Submodule (S q) (V q)} {Y ξ} (h : T.len (fun q => (X q).map (g q)) Y = 0) (m : ξ ∈ T.G.closure (T.lim X)) :
    T.map g ξ ∈ T.G.closure (T.lim Y) := by
  refine (show _ ≤ (T.G.closure _).comap (T.map g) from ?_) m
  rw [← T.G.closure_comap, T.G.le_closure_iff, T.G.closure_left, ← T.G.map_left, ← h, ← T.len_lim, T.lim_map]

def cols : (T.Space fun q => Ω → V q) →ₗ[∀ q, S q] Ω → T.Space V := .pi fun ω => T.map fun _ => .proj ω

@[simp] theorem cols_cls (x : ∀ q, Ω → V q) (ω) : T.cols (T.cls x) ω = T.cls (x · ω) := rfl

theorem cols_injective [Finite Ω] : Function.Injective (T.cols (Ω := Ω) (V := V)) := by
  classical
  have := Fintype.ofFinite Ω
  refine Function.LeftInverse.injective (g := fun ξ => ∑ ω, T.map (fun q => .single _ (fun _ => V q) ω) (ξ ω)) (T.cls_surjective.forall.2 fun x => ?_)
  simp only [cols_cls, map_cls, ← map_sum]; exact congrArg _ (funext₂ fun _ _ => by simp)

theorem len_cols [Finite Ω] (X Y : ∀ q, Submodule (S q) (Ω → V q)) : T.G ((T.lim X).map T.cols) ((T.lim Y).map T.cols) = T.len X Y :=
  (T.G.map_eq T.cols_injective ..).trans (T.len_lim X Y)

theorem cols_pi (X : ∀ q, Submodule (S q) (V q)) : (T.lim fun q => pi .univ fun _ : Ω => X q).map T.cols = pi .univ fun _ => T.lim X := by
  refine le_antisymm ?_ fun ξ m => ?_
  · rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩ ω i; exact ⟨(x · ω), (m · ω i), rfl⟩
  choose x m e using fun ω => m ω trivial
  exact ⟨_, ⟨fun q ω => x ω q, fun q ω _ => m ω q, rfl⟩, funext e⟩
end Limit

variable (F V) in
structure Action where
  term : I → ℕ
  act (q : I) : F →+* Module.End (S q) (V q)
  tendsto : Filter.Tendsto term T.𝒰 late

namespace Action
variable {T} (φ : Action F V T) {X Y Γ : ∀ q, Submodule (S q) (V q)}

def ops : (ℕ → F) →+* Module.End (∀ q, S q) (T.Space V) := .mk'
  ⟨⟨fun z => T.map fun q => φ.act q (z (φ.term q)), LinearMap.ext (T.cls_surjective.forall.2 (by simp))⟩, fun _ _ => LinearMap.ext (T.cls_surjective.forall.2 (by simp))⟩
  fun _ _ => LinearMap.ext (T.cls_surjective.forall.2 fun x => (congrArg T.cls (funext fun q => DFunLike.congr_fun (map_add (φ.act q) _ _) (x q))).trans (map_add T.cls _ _))

def shares : Submodule (∀ q, S q) (T.Space V) := ⨆ z : {z : I → F // Filter.Tendsto (‖z ·‖) T.𝒰 (𝓝 0)}, T.lim fun q => (φ.act q (z.1 q)).range

def Far : Type := T.Space V ⧸ φ.shares
instance : AddCommGroup φ.Far := inferInstanceAs (AddCommGroup (_ ⧸ _))
instance : Module (∀ q, S q) φ.Far := inferInstanceAs (Module _ (_ ⧸ _))

def far : T.Space V →ₗ[∀ q, S q] φ.Far := mkQ _
theorem far_surjective : Function.Surjective φ.far := mkQ_surjective _
@[simp] theorem ker_far : φ.far.ker = φ.shares := ker_mkQ _

theorem exists_hom : ∃ ρ : UltraPower F late →+* Module.End (∀ q, S q) φ.Far, ∀ z ξ, ρ (.mk late z) (φ.far ξ) = φ.far (φ.ops z ξ) := by
  obtain ⟨ρ, e⟩ : ∃ ρ : (ℕ → F) → Module.End (∀ q, S q) φ.Far, ∀ z ξ, ρ z (φ.far ξ) = φ.far (φ.ops z ξ) :=
    ⟨fun z => mapQ _ _ (φ.ops z) (iSup_le fun w => map_le_iff_le_comap.1 (le_iSup_of_le ⟨fun q => z (φ.term q) * w.1 q, squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => rank_mul_le_right ..) w.2⟩ ((T.lim_map _).ge.trans (by simp only [map_mul, Module.End.mul_eq_comp, LinearMap.range_comp, le_refl])))), fun _ _ => rfl⟩
  have ext {a b : Module.End (∀ q, S q) φ.Far} (h : ∀ ξ, a (φ.far ξ) = b (φ.far ξ)) : a = b := LinearMap.ext (φ.far_surjective.forall.2 h)
  let ψ : (ℕ → F) →+* _ := .mk' ⟨⟨ρ, ext (by simp [e])⟩, fun _ _ => ext (by simp [e])⟩ fun _ _ => ext (by simp [e])
  exact ⟨(UltraPower.mk late).liftOfSurjective (UltraPower.mk_surjective late) ⟨ψ, fun z m => ext <| T.cls_surjective.forall.2 fun x => (e z _).trans <| φ.ker_far.ge <|
    mem_iSup_of_mem ⟨z ∘ φ.term, by simpa [RingHom.mem_ker.1 m] using! (UltraPower.tendsto_rank late z).comp φ.tendsto⟩ ⟨_, fun q => ⟨x q, rfl⟩, rfl⟩⟩,
    fun z => by rw [RingHom.liftOfRightInverse_comp_apply]; exact e z⟩

def hom : UltraPower F late →+* Module.End (∀ q, S q) φ.Far := φ.exists_hom.choose
@[simp] theorem hom_far (z ξ) : φ.hom (.mk late z) (φ.far ξ) = φ.far (φ.ops z ξ) := φ.exists_hom.choose_spec z ξ

def sub (X : ∀ q, Submodule (S q) (V q)) : Submodule (∀ q, S q) φ.Far := (T.G.closure (T.lim X)).map φ.far

def subs (X : ∀ q, Submodule (S q) (Ω → V q)) : Submodule (∀ q, S q) (Ω → φ.Far) := ((T.lim X).map T.cols).map (φ.far.compLeft Ω)

def IsEven (Γ : ∀ q, Submodule (S q) (V q)) : Prop := T.G (T.lim Γ ⊓ φ.shares) ⊥ = 0

variable (K) in
theorem isEven [Serves K F] (fin : T.len Γ (fun _ => ⊥) ≠ ∞) (full : ∀ q c, ∀ ξ ∈ Γ q, φ.act q (emb K F c) ξ ∈ Γ q) : φ.IsEven Γ := by
  rw [IsEven, shares, Directed.inf_iSup_eq fun a b => ?_, T.G.iSup_eq_zero]; swap
  · choose y x w l using fun m => Grand.Variety.exists_gcd (a.1 m) (b.1 m)
    have le {q c} (e : y q * c = c) : (φ.act q c).range ≤ (φ.act q (y q)).range := by rw [← e, map_mul]; exact LinearMap.range_comp_le_range ..
    exact ⟨⟨y, squeeze_zero (fun _ => norm_nonneg _) l (by simpa using a.2.add b.2)⟩, T.lim_mono (le <| x ·), T.lim_mono (le <| w ·)⟩
  intro z
  let R (q) := (φ.act q (z.1 q)).range
  have small : T.len (fun q => Γ q ⊓ R q) (fun _ => ⊥) = 0 := bot_unique ((ultralimit_mono₂ fun q => share_le K _ _ (full q) _).trans
    ((ultralimit_eq_iff_tendsto.2 (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal z.2) (.inr fin) (tendsto_ultralimit₂ ..) (by simp))).trans (by simp)).le)
  have eq : T.len Γ R = T.len Γ fun _ => ⊥ := by
    rw [← add_zero (T.len Γ R), ← small, ← ultralimit_add₂]; exact congrArg _ (funext fun q => by rw [← Gauge.self_inf, Gauge.add_of_le _ inf_le_left bot_le])
  have := T.G.add_of_le (inf_le_left (a := T.lim Γ) (b := T.lim R)) bot_le
  rw [T.G.self_inf, T.len_lim, eq, ← T.lim_bot, T.len_lim, T.lim_bot] at this
  exact bot_unique ((ENNReal.add_le_add_iff_left fin).1 (this.trans (add_zero _).symm).le)

theorem sub_mono (h : T.len X Y = 0) : φ.sub X ≤ φ.sub Y := map_mono (by simpa [T.G.le_closure_iff])
theorem same_sub (X) : Same T.G ((T.lim X).map φ.far) (φ.sub X) := (Same.closure _).map _

theorem map_sub_le {z : ℕ → F} (h : T.len (fun q => (X q).map (φ.act q (z (φ.term q)))) Y = 0) : ∀ ξ ∈ φ.sub X, φ.hom (.mk late z) ξ ∈ φ.sub Y := by
  rintro _ ⟨ξ, m, rfl⟩
  refine ⟨_, (show _ ≤ (T.G.closure _).comap (φ.ops z) from ?_) m, (φ.hom_far ..).symm⟩
  rw [← T.G.closure_comap, T.G.le_closure_iff, T.G.closure_left, ← T.G.map_left, ← h, ← T.len_lim, T.lim_map]; rfl

theorem same_map (z : ℕ → F) (X) : Same T.G ((φ.sub X).map (φ.hom (.mk late z))) (φ.sub fun q => (X q).map (φ.act q (z (φ.term q)))) :=
  ((φ.same_sub X).map _).symm.trans (.trans (.of_eq (by rw [T.lim_map, ← map_comp, ← map_comp]; exact congrArg (map · _) (LinearMap.ext (φ.hom_far z)))) (φ.same_sub _))

theorem same_sup (X Y) : Same T.G (φ.sub X ⊔ φ.sub Y) (φ.sub fun q => X q ⊔ Y q) :=
  ((φ.same_sub X).sup (φ.same_sub Y)).symm.trans (.trans (.of_eq (by rw [T.lim_sup, Submodule.map_sup])) (φ.same_sub _))

theorem sub_bot : Same T.G ⊥ (φ.sub fun _ => ⊥) := (Same.of_eq (by simp)).trans (φ.same_sub _)

theorem len_sub_le (N N') : T.G (φ.sub N) (φ.sub N') ≤ T.len N N' := ((φ.same_sub N).eq (φ.same_sub N')).ge.trans ((T.G.map_le φ.far _ _).trans (T.len_lim N N').le)

theorem limitSubmodule_bot_le_length (N : ∀ q, Submodule (S q) (Ω → V q)) : T.G (φ.subs N) ⊥ ≤ T.len N fun _ => ⊥ := by
  simpa only [T.lim_bot, Submodule.map_bot, subs] using ((T.G.map_le (φ.far.compLeft Ω) _ _).trans (T.G.map_le T.cols _ _)).trans (T.len_lim N fun _ => ⊥).le

namespace IsEven
variable {φ} (h : φ.IsEven Γ)
include h

theorem len_sub (a : T.len X Γ = 0) (b : T.len Y Γ = 0) : T.G (φ.sub X) (φ.sub Y) = T.len X Y := by
  rw [← (φ.same_sub X).eq (φ.same_sub Y), map_eq_of_ker T.G _ (C := T.lim Γ) (by simpa) (by simpa) (by simpa), T.len_lim]

theorem map_cols [Fintype Ω] {A B : Submodule (∀ q, S q) (Ω → T.Space V)} (a : T.G A (pi .univ fun _ => T.lim Γ) = 0) (b : T.G B (pi .univ fun _ => T.lim Γ) = 0) :
    T.G (A.map (φ.far.compLeft Ω)) (B.map (φ.far.compLeft Ω)) = T.G A B := map_eq_of_ker T.G _ a b <| by
  rw [← pi_univ_bot]
  exact bot_unique ((T.G.mono_left (X' := pi .univ fun _ => T.lim Γ ⊓ φ.shares) (by rintro ξ ⟨m, k⟩ ω i; exact ⟨m ω i, φ.ker_far.le (congrFun k ω)⟩)).trans
    ((T.G.pi ..).trans (Finset.sum_eq_zero fun _ _ => h)).le)

theorem limitSubmodule_eq_length [Fintype Ω] {X Y : ∀ q, Submodule (S q) (Ω → V q)} (a : T.len X (fun q => pi .univ fun _ => Γ q) = 0) (b : T.len Y (fun q => pi .univ fun _ => Γ q) = 0) :
    T.G (φ.subs X) (φ.subs Y) = T.len X Y := (h.map_cols (T.cols_pi Γ ▸ (T.len_cols ..).trans a) (T.cols_pi Γ ▸ (T.len_cols ..).trans b)).trans (T.len_cols X Y)

theorem eq_zero {ξ} (m : ξ ∈ T.G.closure (T.lim Γ)) (e : φ.far ξ = 0) : ξ = 0 :=
  T.closed_bot ((((Same.closure _).inf (.of_eq rfl)).eq (.of_eq rfl)).symm.trans h) ⟨m, φ.ker_far.le e⟩

theorem exists_lift : ∃ ι : φ.sub Γ →ₗ[∀ q, S q] T.Space V, ι.range = T.G.closure (T.lim Γ) ∧ ∀ ξ, φ.far (ι ξ) = ξ := by
  let e := LinearEquiv.ofBijective (φ.far.submoduleMap (T.G.closure (T.lim Γ)))
    ⟨(injective_iff_map_eq_zero _).2 fun ξ z => Subtype.ext (h.eq_zero ξ.2 (congrArg Subtype.val z)), LinearMap.submoduleMap_surjective _ _⟩
  exact ⟨Submodule.subtype _ ∘ₗ e.symm.toLinearMap, (LinearEquiv.range_comp ..).trans (range_subtype _), fun ξ => congrArg Subtype.val (e.apply_symm_apply ξ)⟩
end IsEven
end Action
end FormsAsCovers.Summit.Robustness.Bridge
