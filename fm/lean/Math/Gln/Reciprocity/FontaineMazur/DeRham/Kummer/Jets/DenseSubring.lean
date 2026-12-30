import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Basic

noncomputable section

open Polynomial Submodule

namespace FontaineMazurTheory.DeRham.Kummer.Jets

open Jet (orderSupportSubmodule mem_orderSupportSubmodule IsSystem relLength copies Covers disc)

variable {O L α β Γ : Type} [CommRing O] [CommRing L] [Algebra O L] {𝔭 : Ideal O} {ϖ : L} {m n : ℕ}

structure IsLocalModel (𝔭 : Ideal O) (ϖ : L) : Prop where
  map_eq : 𝔭.map (algebraMap O L) = Ideal.span {ϖ}
  dense : ∀ (m : ℕ) (a : L), ∃ b, ϖ ^ m ∣ a - algebraMap O L b
  dvd_iff : ∀ {m : ℕ} {a : O}, ϖ ^ m ∣ algebraMap O L a ↔ a ∈ 𝔭 ^ m

variable (L) in
def extendScalars : (α → O[X]) →ₗ[O] α → L[X] :=
  (Polynomial.mapAlgHom (Algebra.ofId O L)).toLinearMap.compLeft α

@[simp] theorem extendScalars_apply (f : α → O[X]) (a : α) :
    extendScalars L f a = (f a).map (algebraMap O L) := rfl

variable (L) in
def up (A : Submodule O (α → O[X])) : Submodule L (α → L[X]) := span L (extendScalars L '' (A : Set (α → O[X])))

variable (O) in
def down (B : Submodule L (α → L[X])) : Submodule O (α → O[X]) := (B.restrictScalars O).comap (extendScalars L)

theorem gc : GaloisConnection (up (α := α) L) (down O) := fun _ _ => span_le.trans Set.image_subset_iff

theorem up_sup (A A' : Submodule O (α → O[X])) : up L (A ⊔ A') = up L A ⊔ up L A' :=
  (gc (O := O) (L := L) (α := α)).l_sup

theorem mem_down {B : Submodule L (α → L[X])} {f : α → O[X]} : f ∈ down O B ↔ extendScalars L f ∈ B := .rfl

theorem down_copies (B : Submodule L (α → L[X])) : down O (copies β B) = copies β (down O B) := by
  ext; simp only [mem_down, mem_copies]; rfl

theorem up_smul (I : Ideal O) (A : Submodule O (α → O[X])) :
    up L (I • A) = I.map (algebraMap O L) • up L A := by
  refine le_antisymm (gc.l_le (smul_le.2 fun a ha f hf => ?_)) ?_
  · rw [mem_down, map_smul, ← algebraMap_smul L a]
    exact smul_mem_smul (Ideal.mem_map_of_mem _ ha) (gc.le_u_l A hf)
  rw [Ideal.map, up, span_smul_span, span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
  exact subset_span ⟨a • f, smul_mem_smul ha hf, by simp⟩

theorem mem_of_coeff [Finite α] [DecidableEq α] {N : Submodule O (α → O[X])} {f : α → O[X]}
    (h : ∀ a j, (f a).coeff j ≠ 0 → (f a).coeff j • (Pi.single a (X ^ j) : α → O[X]) ∈ N) : f ∈ N := by
  have := Fintype.ofFinite α
  rw [← Finset.univ_sum_single f]
  refine sum_mem fun a _ => ?_
  change f a ∈ N.comap (.single O (fun _ => O[X]) a)
  rw [(f a).as_sum_support]
  exact sum_mem fun j hj => by
    simpa only [← smul_X_eq_monomial, mem_comap, map_smul] using! h a j (mem_support_iff.1 hj)

theorem up_slab_eq_slab [Finite α] (s : Set α) (n : ℕ) : up L (orderSupportSubmodule O s n) = orderSupportSubmodule L s n := by
  classical
  refine le_antisymm (gc.l_le fun f hf a j h => by simp [hf a j h]) fun f hf => mem_of_coeff fun a j ne =>
    smul_mem _ _ (subset_span ⟨Pi.single a (X ^ j), fun b k h => ?_, funext fun b => ?_⟩)
  · have := mt (hf a j) ne
    by_cases e : b = a <;> simp [e]
    grind
  · by_cases e : b = a <;> simp [e]

theorem up_top [Finite α] : up L (⊤ : Submodule O (α → O[X])) = ⊤ := by
  have (O : Type) [CommRing O] : orderSupportSubmodule O (.univ : Set α) 0 = ⊤ := eq_top_iff'.2 fun _ => by simp [mem_orderSupportSubmodule]
  rw [← this, up_slab_eq_slab, this]

def IsOpenAt (ϖ : L) (m : ℕ) (B : Submodule L (α → L[X])) : Prop := ∀ f, ϖ ^ m • f ∈ B

theorem IsOpenAt.mono {B B' : Submodule L (α → L[X])} (h : IsOpenAt ϖ m B) (le : B ≤ B') : IsOpenAt ϖ m B' :=
  fun f => le (h f)

theorem isOpenAt_iff {B : Submodule L (α → L[X])} : IsOpenAt ϖ m B ↔ Ideal.span {ϖ} ^ m • ⊤ ≤ B := by
  simp only [IsOpenAt, SetLike.le_def, mem_pow_smul]
  simp

theorem IsOpenAt.copies {B : Submodule L (α → L[X])} (h : IsOpenAt ϖ m B) : IsOpenAt ϖ m (copies β B) :=
  fun f => mem_copies.2 fun b => h fun a => f (b, a)

namespace IsLocalModel

variable (H : IsLocalModel 𝔭 ϖ) {A : Submodule O (α → O[X])} {B : Submodule L (α → L[X])}
include H

theorem up_pow_smul (n : ℕ) (A : Submodule O (α → O[X])) : up L (𝔭 ^ n • A) = Ideal.span {ϖ} ^ n • up L A := by
  rw [up_smul, Ideal.map_pow, H.map_eq]

theorem exists_near {v : α → L[X]} (hv : v ∈ up L A) (m : ℕ) :
    ∃ f ∈ A, ∃ g, v = extendScalars L f + ϖ ^ m • g := by
  induction hv using span_induction with
  | mem _ h => obtain ⟨f, hf, rfl⟩ := h; exact ⟨f, hf, 0, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨f, hf, g, rfl⟩, f', hf', g', rfl⟩ := And.intro h h'
    exact ⟨f + f', add_mem hf hf', g + g', by rw [map_add]; module⟩
  | smul a _ _ h =>
    obtain ⟨f, hf, g, rfl⟩ := h
    obtain ⟨b, c, e⟩ := H.dense m a
    refine ⟨b • f, smul_mem _ _ hf, c • extendScalars L f + a • g, ?_⟩
    rw [map_smul, ← algebraMap_smul L b, sub_eq_iff_eq_add.1 e]
    generalize algebraMap O L b = b'
    module

theorem down_sup (hB : IsOpenAt ϖ m B) (A : Submodule O (α → O[X])) : down O (up L A ⊔ B) = A ⊔ down O B := by
  refine le_antisymm (fun f hf => ?_) (sup_le (gc.le_u le_sup_left) (gc.monotone_u le_sup_right))
  obtain ⟨v, hv, w, hw, e⟩ := mem_sup.1 (mem_down.1 hf)
  obtain ⟨f', hf', g, rfl⟩ := H.exists_near hv m
  rw [← add_sub_cancel f' f]
  refine add_mem_sup hf' ?_
  rw [mem_down, map_sub, ← e, add_assoc, add_sub_cancel_left]
  exact add_mem (hB g) hw

variable [Finite α] [Finite β]

theorem le_down (hB : IsOpenAt ϖ m B) : 𝔭 ^ m • ⊤ ≤ down O B :=
  gc.le_u (by rwa [H.up_pow_smul, up_top, ← isOpenAt_iff])

theorem isOpenAt_up (hA : 𝔭 ^ m • ⊤ ≤ A) : IsOpenAt ϖ m (up L A) := by
  rw [isOpenAt_iff, ← up_top (O := O), ← H.up_pow_smul]
  exact gc.monotone_l hA

theorem down_up (hA : 𝔭 ^ m • ⊤ ≤ A) : down O (up L A) = A := by
  classical
  rw [← sup_eq_left.2 (isOpenAt_iff.1 (H.isOpenAt_up hA)), H.down_sup (isOpenAt_iff.2 le_rfl), sup_eq_left]
  intro f hf
  obtain ⟨g, -, e⟩ := mem_pow_smul.1 (mem_down.1 hf)
  exact hA (mem_of_coeff fun a j _ => smul_mem_smul
    (H.dvd_iff.1 ⟨(g a).coeff j, by simpa using congrArg (fun v => (v a).coeff j) e.symm⟩) trivial)

theorem up_down (hB : IsOpenAt ϖ m B) : up L (down O B) = B := by
  refine (gc.l_u_le B).antisymm fun v hv => ?_
  obtain ⟨f, -, g, rfl⟩ := H.exists_near (v := v) (up_top.ge trivial) m
  exact add_mem (subset_span ⟨f, (B.add_mem_iff_left (hB g)).1 hv, rfl⟩) (H.isOpenAt_up (H.le_down hB) g)

theorem relLength_le (hB : IsOpenAt ϖ m B) (A : Submodule O (α → O[X])) :
    relLength A (down O B) ≤ relLength (up L A) B := by
  let F (N : Submodule O (_ ⧸ down O B)) := (up L (N.comap (mkQ _))).map B.mkQ
  have back (N) : down O ((F N).comap B.mkQ) = N.comap (mkQ _) := by
    rw [comap_map_mkQ, sup_comm, H.down_sup hB, sup_eq_left.2 (le_comap_mkQ ..)]
  have mono : StrictMono F := Monotone.strictMono_of_injective
    (fun _ _ h => map_mono (gc.monotone_l (comap_mono h))) fun N N' h =>
    comap_injective_of_surjective (mkQ_surjective _) (by rw [← back, h, back])
  rw [relLength, relLength, Module.length_submodule, Module.length_submodule]
  refine (Order.height_le_height_apply_of_strictMono F mono _).trans_eq ?_
  simp only [F, comap_map_mkQ, up_sup, H.up_down hB, Submodule.map_sup, mkQ_map_self, bot_sup_eq]

theorem exists_map (hB : IsOpenAt ϖ m B) (ψ : (β → L[X]) →ₗ[L] α → L[X]) :
    ∃ φ : (β → O[X]) →ₗ[O] α → O[X], (down O B).comap φ = down O (B.comap ψ) ∧
      ∀ A, A.map φ ⊔ down O B = down O ((up L A).map ψ ⊔ B) := by
  obtain ⟨φ, e⟩ := Module.projective_lifting_property (B.mkQ.restrictScalars O ∘ₗ extendScalars L)
      ((B.mkQ ∘ₗ ψ).restrictScalars O ∘ₗ extendScalars L) fun v => by
    obtain ⟨v, rfl⟩ := B.mkQ_surjective v
    obtain ⟨f, -, g, rfl⟩ := H.exists_near (v := v) (up_top.ge trivial) m
    exact ⟨f, ((Submodule.Quotient.eq B).2 (by simpa using hB g)).symm⟩
  have key (B') (le : B ≤ B') : (down O B').comap φ = down O (B'.comap ψ) := Submodule.ext fun f => by
    have := le ((Submodule.Quotient.eq B).1 (LinearMap.congr_fun e f))
    exact ⟨fun h => (B'.sub_mem_iff_right h).1 this, fun h => (B'.sub_mem_iff_left h).1 this⟩
  refine ⟨φ, key B le_rfl, fun A => ?_⟩
  rw [← H.down_sup hB]
  refine congrArg _ (eq_of_forall_ge_iff fun B' => ?_)
  rw [sup_le_iff, sup_le_iff]
  exact and_congr_left fun le => by rw [gc.le_iff_le, map_le_iff_le_comap, key B' le, map_le_iff_le_comap, gc.le_iff_le]

theorem isSystem {c Δ : ℕ} {Y : ℕ → Submodule L (α → L[X])} (h : IsSystem (Ideal.span {ϖ}) c Δ Y) :
    IsSystem 𝔭 c Δ fun n => down O (Y n) := by
  have hY (n) := isOpenAt_iff.2 (h.bounded n)
  refine ⟨fun le => ?_, fun n => H.le_down (hY n), fun n t => ?_⟩
  · rw [sup_comm, ← H.down_sup (hY _), up_slab_eq_slab, sup_comm, h.sup_orderSupportSubmodule le]
  obtain ⟨ψ, h₁, h₂⟩ := h.shift n t
  obtain ⟨φ, e₁, e₂⟩ := H.exists_map (hY (n + t)) ψ
  refine ⟨φ, .trans ?_ (H.down_up (m := Δ * t + c * n) (le_sup_of_le_left ?_)), fun a j => ?_⟩
  · rw [e₁, h₁, up_sup, H.up_pow_smul, H.up_down (hY n), up_slab_eq_slab]
  · rw [pow_add, mul_smul]
    exact smul_mono_right _ (H.le_down (hY n))
  · rw [e₂, ← H.down_sup (hY _), up_slab_eq_slab, up_slab_eq_slab, h₂]

theorem covers {c c' Δ Δ' A : ℕ} {Y : ℕ → Submodule L (α → L[X])} {Y' : ℕ → Submodule L (β → L[X])}
    {π : α → β → α} (hY : IsSystem (Ideal.span {ϖ}) c Δ Y) (hY' : IsSystem (Ideal.span {ϖ}) c' Δ' Y')
    (h : Covers (Ideal.span {ϖ}) A Y Y' π) : Covers 𝔭 A (fun n => down O (Y n)) (fun n => down O (Y' n)) π := by
  refine ⟨h.1, h.2.imp fun C h n => ?_⟩
  obtain ⟨ψ, h₁, h₂, h₃⟩ := h n
  have o := (isOpenAt_iff.2 (hY.bounded n)).copies (β := β)
  have o' := (isOpenAt_iff.2 (hY'.bounded n)).copies (β := α)
  obtain ⟨φ, e₁, e₂⟩ := H.exists_map o' ψ
  simp only [← down_copies]
  refine ⟨φ, e₁ ▸ gc.monotone_u h₁, (H.relLength_le o _).trans ?_, fun g j => ⟨?_, ?_⟩⟩
  · rwa [e₁, H.up_pow_smul, H.up_down (o.mono h₁)]
  · refine le_sup_left.trans ((e₂ _).trans_le ?_)
    rw [← H.down_sup o', up_slab_eq_slab, up_slab_eq_slab]
    exact gc.monotone_u (sup_le (h₃ g j).1 le_sup_right)
  · rw [e₂]
    exact (H.relLength_le (o'.mono le_sup_right) _).trans (by simpa only [up_slab_eq_slab] using (h₃ g j).2)

theorem disc_eq (z : α → O) (r : O) :
    disc 𝔭 z r = fun n => down O (disc (Ideal.span {ϖ}) (fun γ => algebraMap O L (z γ)) (algebraMap O L r) n) := by
  have comm (P : O[X]) : extendScalars L (Jet.expand z r P) =
      Jet.expand (fun γ => algebraMap O L (z γ)) (algebraMap O L r) (P.map (algebraMap O L)) := funext fun γ => by
    change (P.comp _).map (algebraMap O L) = (P.map (algebraMap O L)).comp _
    simp [Polynomial.map_comp]
  have : up L (LinearMap.range (Jet.expand z r)) =
      LinearMap.range (Jet.expand (fun γ => algebraMap O L (z γ)) (algebraMap O L r)) := by
    refine le_antisymm (gc.l_le fun _ ⟨P, e⟩ => ⟨_, e ▸ (comm P).symm⟩) ?_
    rintro _ ⟨P, rfl⟩
    induction P using Polynomial.induction_on' with
    | add _ _ h h' => rw [map_add]; exact add_mem h h'
    | monomial j a =>
      rw [← smul_X_eq_monomial, map_smul]
      exact smul_mem _ _ (subset_span ⟨_, ⟨X ^ j, rfl⟩, by simp [comm]⟩)
  funext n
  rw [disc, disc, (gc (O := O) (L := L) (α := α)).u_iInf]
  refine iInf_congr fun m => (H.down_up le_sup_right).symm.trans ?_
  rw [up_sup, up_sup, this, up_slab_eq_slab, H.up_pow_smul, up_top]

end IsLocalModel

end FontaineMazurTheory.DeRham.Kummer.Jets
