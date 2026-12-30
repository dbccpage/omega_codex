import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRochTheorems

noncomputable section
namespace QuaternionForms.Global.Export.Triangle
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers MulOpposite
open GaussianFoundations.Motives.GaloisCurveConstruction (Span)
variable {B : Type} [Ring B] {k w : ℕ}

def pad (k : ℕ) : (Fin k → B) →ₗ[Bᵐᵒᵖ] Poly B where
  toFun x := .onFinset (.range k) (fun n => if h : n < k then x ⟨n, h⟩ else 0) (by simp +contextual)
  map_add' _ _ := by ext; simp; split <;> simp
  map_smul' _ _ := by ext; simp

theorem pad_apply (x : Fin k → B) (n) : pad k x n = if h : n < k then x ⟨n, h⟩ else 0 := rfl
@[simp] theorem pad_coe (x : Fin k → B) (n : Fin k) : pad k x n = x n := by simp [pad_apply]
theorem pad_mem (x : Fin k → B) : pad k x ∈ width B k := mem_width.2 fun _ h => by simp [pad_apply, h]

theorem exists_pad {u : Poly B} (h : u ∈ width B k) : ∃ x, pad k x = u :=
  ⟨(u ·), by ext n; simpa [pad_apply, eq_comm] using mem_width.1 h n⟩

def pad₂ (k w : ℕ) : (Fin k × Fin w → B) →ₗ[Bᵐᵒᵖ] Poly₂ B :=
  .pi fun n => if h : n < w then pad k ∘ₗ .funLeft _ _ (·, ⟨n, h⟩) else 0

theorem pad₂_apply (x : Fin k × Fin w → B) (n) : pad₂ k w x n = if h : n < w then pad k fun i => x (i, ⟨n, h⟩) else 0 := by
  rw [pad₂, LinearMap.pi_apply]; split <;> rfl

@[simp] theorem pad₂_coe (x : Fin k × Fin w → B) (n : Fin w) : pad₂ k w x n = pad k fun i => x (i, n) := by simp [pad₂_apply]

theorem pad₂_mem_box {x : Fin k × Fin w → B} {X Y} :
    pad₂ k w x ∈ Global.box X Y ↔ (∀ m, (pad w fun n => x (m, n)) ∈ X) ∧ ∀ n, (pad k fun m => x (m, n)) ∈ Y := by
  have e (m : Fin k) n : pad₂ k w x n m = pad w (fun n => x (m, n)) n := by rw [pad₂_apply, pad_apply]; split <;> simp
  refine mem_box.trans (and_congr ⟨fun h m => ?_, fun h m => ?_⟩ ⟨fun h n => by simpa using h n, fun h n => by rw [pad₂_apply]; split <;> simp [h]⟩)
  · obtain ⟨u, a, b⟩ := h m
    rwa [← Finsupp.ext fun n => (b n).trans (e m n)]
  · by_cases l : m < k
    · exact ⟨_, h ⟨m, l⟩, fun n => (e _ n).symm⟩
    · exact ⟨0, zero_mem _, fun n => by rw [pad₂_apply]; split <;> simp [pad_apply, l]⟩

theorem pad₂_mem (x : Fin k × Fin w → B) (n) : pad₂ k w x n ∈ width B k := by rw [pad₂_apply]; split <;> simp [pad_mem]

theorem row_zero {d : Poly₂ B} {X Y} (h : d ∈ Global.box X Y) (l : X ≤ width B w) {n} (m : w ≤ n) : d n = 0 :=
  Finsupp.ext fun i => let ⟨_, a, b⟩ := (mem_box.1 h).1 i; (b n).symm.trans (mem_width.1 (l a) n m)

theorem exists_pad₂ {d : Poly₂ B} (z : ∀ n, w ≤ n → d n = 0) (h : ∀ n : Fin w, d n ∈ width B k) : ∃ x, pad₂ k w x = d := by
  choose x e using fun n => exists_pad (h n)
  exact ⟨fun q => x q.2 q.1, funext fun n => by simpa [pad₂_apply, e, eq_comm] using z n⟩

theorem eventually_width (u : Poly B) : ∀ᶠ k in Filter.atTop, u ∈ width B k :=
  (u.support.eventually_all.2 fun n _ => Filter.eventually_gt_atTop n).mono fun _ h => mem_width.2 fun n l => by simpa using mt (h n) l.not_gt

variable {Λ Λ' : Lin} [World Λ] [World Λ'] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L] {φ : OpsIn L Λ}
  {α : Translations L Z} {P Q : Profile Z} {ι : Type} [Finite ι]

theorem nearly_map {U V : Type} [AddCommGroup U] [Module (Entire L)ᵐᵒᵖ U] [AddCommGroup V] [Module (Entire L)ᵐᵒᵖ V] {ε δ : ℝ}
    {X Y : Submodule (Entire L)ᵐᵒᵖ U} {X' Y'} (h : Nearly δ X Y) (e : δ ≤ ε) (f : U →ₗ[(Entire L)ᵐᵒᵖ] V) (x : X' ≤ X.map f) (y : Y ≤ .comap f Y') :
    Nearly ε X' Y' := by
  obtain ⟨u, q, r, l⟩ := h
  refine ⟨f u, q, r.trans e, ?_⟩
  grw [x, l, Submodule.map_sup, Submodule.map_le_iff_le_comap.2 y]; simp [Submodule.map_span]

theorem ext_apply (φ : OpsIn L Λ) {a b : L} (h : ∀ m, φ a m = φ b m) : a = b := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← φ.rank_map, map_sub, Op.ext h, ← map_sub, φ.rank_map]; simp

theorem coe_sum {κ : Type} (s : Finset κ) (f : κ → Entire L) : ((∑ i ∈ s, f i : Entire L) : L) = ∑ i ∈ s, (f i : L) := map_sum (entire L).incl ..

theorem anti (T : Kernels α) (h : P ≤ Q) : T.K Q ≤ T.K P := by rw [← sup_eq_right.2 h, T.sup]; exact inf_le_left

theorem lat_anti (T : Kernels α) (h : P ≤ Q) : T.lat Q w ≤ T.lat P w := fun _ m => ⟨anti T h m.1, m.2⟩

theorem D_anti (T : Kernels α) (h : P ≤ Q) : T.D Q w ≤ T.D P w :=
  Submodule.span_mono fun _ ⟨m, u, s, a, b⟩ => ⟨m, u, s, fun i => lat_anti T h (a i), b⟩

theorem ofEnt_mem {u : Poly (Entire L)} : ofEnt u ∈ width L w ↔ u ∈ width _ w := by simp [mem_width, ← CSubring.Ty.coe_inj]

namespace Rel
variable {s : Span Λ' Λ} {X' Y' : Λ'.Sub ι} {X Y : Λ.Sub ι}

theorem left (κ : Type) [Finite κ] : s.Rel X' X → s.Rel (X'.left κ) (X.left κ) := by rintro ⟨U, rfl, rfl⟩; exact ⟨U.left κ, by simp⟩
theorem right (κ : Type) [Finite κ] : s.Rel X' X → s.Rel (X'.right κ) (X.right κ) := by rintro ⟨U, rfl, rfl⟩; exact ⟨U.right κ, by simp⟩
theorem copy (g) : s.Rel X' X → s.Rel (perm g X') (perm g X) := by rintro ⟨U, rfl, rfl⟩; exact ⟨_, s.i.map_perm g U, s.j.map_perm g U⟩
theorem sup : s.Rel X' X → s.Rel Y' Y → s.Rel (X' ⊔ Y') (X ⊔ Y) := by rintro ⟨U, rfl, rfl⟩ ⟨V, rfl, rfl⟩; exact ⟨U ⊔ V, by simp⟩
theorem inf : s.Rel X' X → s.Rel Y' Y → s.Rel (X' ⊓ Y') (X ⊓ Y) := by rintro ⟨U, rfl, rfl⟩ ⟨V, rfl, rfl⟩; exact ⟨U ⊓ V, by simp⟩
theorem le_iff : s.Rel X' X → s.Rel Y' Y → (X' ≤ Y' ↔ X ≤ Y) := by rintro ⟨U, rfl, rfl⟩ ⟨V, rfl, rfl⟩; simp
theorem rk_eq : s.Rel X' X → rk X = rk X' := by rintro ⟨U, rfl, rfl⟩; simp

end Rel

variable [Large Λ] {M : Model N} (p : φ.PresentsCover N α)

theorem pad_mem_K {x} : pad k x ∈ entPart ((M.kernels p).K P) ↔ x ∈ evecs φ (M.K k P) :=
  (M.mem_K p (ofEnt_mem.2 (pad_mem x))).trans (by simp; rfl)

theorem pad_mem_lat {x} : pad w x ∈ (M.kernels p).lat P w ↔ x ∈ evecs φ (perm M.swap (M.K w P)) :=
  have h := ofEnt_mem.2 (pad_mem x)
  (and_iff_left h).trans ((M.mem_K' p h).trans (by simp; rfl))

theorem pad₂_mem_D (m : M.Mild P) {x} : pad₂ k w x ∈ (M.kernels p).D P w ↔ x ∈ vecs φ.consts (M.D k w P) := by
  rw [M.mem_D p m (pad₂_mem x), and_iff_right fun n h => by simp [pad₂_apply, h]]; simp

theorem neutral_D (m : M.Mild P) (k w) : Neutral (M.D k w P) := (((m.good w).copy _).sections (M.off_K ..) k).neutral

theorem pad₂_mem_entSpan (m : M.Mild P) {x} (h : x ∈ evecs φ (M.D k w P)) : pad₂ k w x ∈ entSpan ((M.kernels p).D P w) := by
  obtain ⟨e, a, b⟩ := p.onto_consts.exists_idem (neutral_D m k w)
  have : x = ∑ j, op (x j) • fun i => (entire L).ofConst (e i j) := funext fun i => CSubring.Ty.ext <| ext_apply φ fun u => by
    simpa [coe_sum] using (b _ (h u) i).symm
  rw [this, map_sum]
  refine sum_mem fun j _ => map_smul (pad₂ k w) (op (x j)) _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (pad₂_mem_D p m).2 (a j), fun n => ?_⟩)
  ext1; simp only [toEnt_apply, pad₂_apply]; split <;> simp [pad_apply, apply_dite (entire L).ofConst]

end QuaternionForms.Global.Export.Triangle
