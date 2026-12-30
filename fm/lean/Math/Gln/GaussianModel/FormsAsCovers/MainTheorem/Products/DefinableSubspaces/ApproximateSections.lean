import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.LimitImageLength

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open GaussianFoundations.Laurent QuaternionForms Submodule

variable {K V U : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup U] [Module Kᵐᵒᵖ U] {δ ε : ℝ}

def stray (S : V →ₗ[Kᵐᵒᵖ] V) (A : Submodule Kᵐᵒᵖ V) : ℝ := xs A (A.comap S)

def skew (S : V →ₗ[Kᵐᵒᵖ] V) (T : U →ₗ[Kᵐᵒᵖ] U) (f : V →ₗ[Kᵐᵒᵖ] U) : ℝ := xs ⊤ (T ∘ₗ f - f ∘ₗ S).ker

def Commute (S : V →ₗ[Kᵐᵒᵖ] V) (T : U →ₗ[Kᵐᵒᵖ] U) {γ : Type*} (f : γ → V →ₗ[Kᵐᵒᵖ] U) (δ : ℝ) : Prop :=
  ∃ (A : Submodule Kᵐᵒᵖ V) (B : Submodule Kᵐᵒᵖ U), xs ⊤ A + xs B ⊥ ≤ δ ∧ ∀ x, ∀ v ∈ A, T (f x v) - f x (S v) ∈ B

structure IsSection (π : V →ₗ[Kᵐᵒᵖ] V) (G : Submodule Kᵐᵒᵖ V) (S : V →ₗ[Kᵐᵒᵖ] V) : Prop where
  mem (v) : S v ∈ G
  ker {v} : π v = 0 → S v = 0
  lift {v} : π v ∈ G.map π → π (S v) = π v

theorem exists_section [IsLat K V] (π : V →ₗ[Kᵐᵒᵖ] V) {G : Submodule Kᵐᵒᵖ V} (h : G.FG) : ∃ S, IsSection π G S := by
  obtain ⟨p, k⟩ := exists_projection (h.map π)
  obtain ⟨s, m, e⟩ := exists_lift_map (u := p) (f := π) (A := G) fun _ ⟨v, e⟩ => e ▸ k.map_mem v
  exact ⟨s ∘ₗ π, fun _ => m ⟨_, rfl⟩, fun z => by simp [z], fun l => congr($e _).trans (k.map_id _ l)⟩

variable {S : V →ₗ[Kᵐᵒᵖ] V} {T : U →ₗ[Kᵐᵒᵖ] U} {γ γ' : Type*} {f : γ → V →ₗ[Kᵐᵒᵖ] U}

theorem stray_nonneg (S : V →ₗ[Kᵐᵒᵖ] V) (A) : 0 ≤ stray S A := relLength_nonneg ..

theorem skew_nonneg (S : V →ₗ[Kᵐᵒᵖ] V) (T : U →ₗ[Kᵐᵒᵖ] U) (f) : 0 ≤ skew S T f := relLength_nonneg ..

@[simp] theorem stray_top : stray S ⊤ = 0 := relLength_eq_zero_of_le le_top

@[simp] theorem stray_bot : stray S ⊥ = 0 := relLength_eq_zero_of_le bot_le

@[simp] theorem skew_zero : skew S T 0 = 0 := relLength_eq_zero_of_le (by simp)

theorem Commute.mono (h : Commute S T f δ) (l : δ ≤ ε) : Commute S T f ε := let ⟨A, B, p, q⟩ := h; ⟨A, B, p.trans l, q⟩

theorem Commute.imp (h : Commute S T f δ) {g : γ' → V →ₗ[Kᵐᵒᵖ] U} (e : ∀ y, ∃ x, f x = g y) : Commute S T g δ :=
  let ⟨A, B, p, q⟩ := h; ⟨A, B, p, fun y => (e y).elim fun x e => e ▸ q x⟩

theorem Commute.of_eq (h : ∀ x v, T (f x v) = f x (S v)) (p : 0 ≤ δ) : Commute S T f δ :=
  ⟨⊤, ⊥, by rwa [relLength_eq_zero_of_le le_rfl, relLength_eq_zero_of_le le_rfl, add_zero], fun x v _ => sub_eq_zero.2 (h x v)⟩

variable [Module.Finite Kᵐᵒᵖ V]

theorem stray_sup (S : V →ₗ[Kᵐᵒᵖ] V) (A B) : stray S (A ⊔ B) ≤ stray S A + stray S B :=
  (relLength_sup_le₂ ..).trans (add_le_add (relLength_mono₂ le_rfl (comap_mono le_sup_left)) (relLength_mono₂ le_rfl (comap_mono le_sup_right)))

theorem stray_inf (S : V →ₗ[Kᵐᵒᵖ] V) (A B) : stray S (A ⊓ B) ≤ stray S A + stray S B :=
  (relLength_inf_le₂ (A ⊓ B) (A.comap S) (B.comap S)).trans (add_le_add (relLength_mono₂ inf_le_left le_rfl) (relLength_mono₂ inf_le_right le_rfl))

theorem stray_map (S : V →ₗ[Kᵐᵒᵖ] V) (T : U →ₗ[Kᵐᵒᵖ] U) (f A) : stray T (map f A) ≤ stray S A + skew S T f := by
  rw [stray, relLength_map_left]
  exact le_trans (relLength_mono₂ le_rfl (by exact fun v m => ⟨S v, m.1, (sub_eq_zero.1 m.2).symm⟩))
    ((relLength_inf_le₂ A (A.comap S) (T ∘ₗ f - f ∘ₗ S).ker).trans (add_le_add le_rfl (relLength_mono₂ le_top le_rfl)))

theorem relLength_iInf_le_sum {κ : Type} [Fintype κ] (A : Submodule Kᵐᵒᵖ V) (B : κ → _) : xs A (⨅ k, B k) ≤ ∑ k, xs A (B k) := by
  rw [← Finset.inf_univ_eq_iInf]
  induction Finset.univ (α := κ) using Finset.cons_induction with
  | empty => exact (relLength_eq_zero_of_le le_top).le
  | cons k _ _ h => rw [Finset.inf_cons, Finset.sum_cons]; exact (relLength_inf_le₂ ..).trans (by linarith)

variable [Module.Finite Kᵐᵒᵖ U]

theorem stray_comap (S : V →ₗ[Kᵐᵒᵖ] V) (T : U →ₗ[Kᵐᵒᵖ] U) (f B) : stray S (comap f B) ≤ stray T B + skew S T f :=
  le_trans (relLength_mono₂ le_rfl (by exact fun v m => show f (S v) ∈ B from (sub_eq_zero.1 m.2).subst (motive := (· ∈ B)) m.1))
    ((relLength_inf_le₂ _ ((B.comap T).comap f) (T ∘ₗ f - f ∘ₗ S).ker).trans (add_le_add (relLength_comap_le₂ ..) (relLength_mono₂ le_top le_rfl)))

section
variable {α β : Type} [Fintype α] [Fintype β] {V : α → Type} {U : β → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, Module.Finite Kᵐᵒᵖ (V i)]
  [∀ i, AddCommGroup (U i)] [∀ i, Module Kᵐᵒᵖ (U i)] (S : ∀ i, V i →ₗ[Kᵐᵒᵖ] V i) (T : ∀ j, U j →ₗ[Kᵐᵒᵖ] U j)

theorem stray_pi (A) : stray (.piMap S) (pi .univ A) = ∑ i, stray (S i) (A i) := relLength_pi₂ A fun i => (A i).comap (S i)

theorem skew_matrix (u : ∀ j i, V i →ₗ[Kᵐᵒᵖ] U j) :
    skew (.piMap S) (.piMap T) (.pi fun j => ∑ i, u j i ∘ₗ .proj i) ≤ ∑ j, ∑ i, skew (S i) (T j) (u j i) := by
  refine (relLength_mono₂ (B' := ⨅ j, pi .univ fun i => (T j ∘ₗ u j i - u j i ∘ₗ S i).ker) le_rfl fun v m => funext fun j => ?_).trans
    ((relLength_iInf_le_sum ..).trans_eq (Finset.sum_congr rfl fun j _ => by rw [← pi_top .univ, relLength_pi₂]; rfl))
  simpa [sub_eq_zero] using Finset.sum_congr (rfl (a := .univ)) fun i _ => sub_eq_zero.1 ((mem_iInf _).1 m j i trivial)

theorem stray_solve [∀ i, Module.Finite Kᵐᵒᵖ (U i)] (u : ∀ j i, V i →ₗ[Kᵐᵒᵖ] U j) (A B i₀) :
    stray (S i₀) ((pi .univ A ⊓ (pi .univ B).comap (.pi fun j => ∑ i, u j i ∘ₗ .proj i)).map (.proj i₀)) ≤
      ∑ i, stray (S i) (A i) + ∑ j, stray (T j) (B j) + ∑ j, ∑ i, skew (S i) (T j) (u j i) := by
  have : skew (.piMap S) (S i₀) (.proj i₀) = 0 := relLength_eq_zero_of_le fun _ _ => sub_self _
  grw [stray_map (.piMap S), stray_inf, stray_comap _ (.piMap T), skew_matrix, stray_pi, stray_pi]; linarith

end

namespace Commute

variable (h : Commute S T f δ) (κ : Type) [Fintype κ]
include h

theorem skew_le (x) : skew S T (f x) ≤ δ := by
  obtain ⟨A, B, p, q⟩ := h
  refine (relLength_triangle₂ _ A _).trans (le_trans (add_le_add le_rfl ?_) p)
  rw [LinearMap.ker, ← relLength_map_left]; exact relLength_mono₂ (map_le_iff_le_comap.2 (q x)) le_rfl

theorem pi {g : γ' → (κ → V) →ₗ[Kᵐᵒᵖ] κ → U} (e : ∀ y i, ∃ (s : Finset κ) (x : κ → γ), ∀ v, g y v i = ∑ j ∈ s, f (x j) (v j)) :
    Commute (S.compLeft κ) (T.compLeft κ) g (Fintype.card κ * δ) := by
  obtain ⟨A, B, p, q⟩ := h
  refine ⟨.pi .univ fun _ => A, .pi .univ fun _ => B, ?_, fun y v m i _ => ?_⟩
  · rw [← pi_top .univ, ← pi_univ_bot, relLength_pi₂, relLength_pi₂]; simp [← mul_add]; gcongr
  · obtain ⟨s, x, e⟩ := e y i
    simpa [e] using B.sum_mem (t := s) fun j _ => q (x j) _ (m j trivial)

theorem pow : Commute (S.compLeft κ) (T.compLeft κ) (f · |>.compLeft κ) (Fintype.card κ * δ) := h.pi κ fun y i => ⟨{i}, fun _ => y, by simp⟩

end Commute

theorem IsSection.commute {π π' G G' B} (h : IsSection π G S) (k : IsSection π' G' T) (comm : ∀ x v, π v = 0 → π' (f x v) = 0) (le : ∀ x, ∀ v ∈ G, f x v ∈ B) :
    Commute S T f (xs π.range (G.map π) + (xs B G' + xs (G' ⊓ π'.ker) ⊥)) := by
  refine ⟨(G.map π).comap π, B.map (T - .id), add_le_add (by rw [← relLength_map_left, Submodule.map_top]) ?_, fun x v m => ⟨_, le x _ (h.mem v), ?_⟩⟩
  · refine (relLength_triangle₂ _ (G'.map (T - .id)) _).trans (add_le_add (relLength_map_le₂ ..) (relLength_mono₂ (map_le_iff_le_comap.2 fun v m => ?_) le_rfl))
    exact ⟨G'.sub_mem (k.mem v) m, by simp [k.lift (mem_map_of_mem m)]⟩
  · have := k.ker (comm x (S v - v) (by simp [h.lift m]))
    simpa [sub_eq_zero] using this

theorem IsSection.fills {π G} (h : IsSection π G S) (A) : xs (map π A) (map π (G ⊓ A)) ≤ xs π.range (G.map π) + stray S A := by
  rw [relLength_map_left, ← Submodule.map_top, relLength_map_left]
  exact le_trans (relLength_mono₂ le_rfl (by exact fun v m => ⟨S v, ⟨h.mem v, m.2⟩, h.lift m.1⟩))
    ((relLength_inf_le₂ A ((G.map π).comap π) (A.comap S)).trans (add_le_add (relLength_mono₂ le_top le_rfl) le_rfl))

theorem IsSection.graph {π G} (h : IsSection π G S) (idem : ∀ v, π (π v) = π v) (A) : xs (G ⊓ comap π A) A ≤ xs (G ⊓ π.ker) ⊥ + stray S A := by
  have : G ⊓ comap π A ≤ G ⊓ π.ker ⊔ A.map S := fun v m => mem_sup.2 ⟨v - S (π v), ⟨G.sub_mem m.1 (h.mem _), by
    simp [h.lift (v := π v) ⟨v, m.1, (idem v).symm⟩, idem]⟩, _, ⟨_, m.2, rfl⟩, sub_add_cancel ..⟩
  exact (relLength_mono₂ this le_rfl).trans ((relLength_sup_le₂ ..).trans (add_le_add (relLength_mono₂ le_rfl bot_le) (relLength_map_left ..).le))

end FormsAsCovers.Summit.Products.Bridges
