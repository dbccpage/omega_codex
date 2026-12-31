import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ShrunkSubspace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GaugedSpaces

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory QuaternionForms RamanujanBound Finset Submodule
open FormsAsCovers.Rate.Fast (HasRows)

variable {G B S R α β κ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [Ring R] [BigLength R]
  [Gauged R] [Fintype α] [Fintype β] [Fintype κ] {N : GrMod 𝒜 (ModuleCat.{0} R)} {a b c g e : G} {s t : B} {T : Set B} {w : κ → B}

local notation "ℓ" => Gauged.gauge (R := R)

variable (𝒜 r) in
structure Generates (g e : G) (T : Set B) (w : κ → B) : Prop where
  mem (k) : w k ∈ 𝒜 g
  out : ∃ (Z : Set B) (y : Fin (r + 1) → Z), (∀ i s, Commute (y i).1 s) ∧ (∀ z : Z, z.1 ∈ 𝒜 e ∧ ∀ k, Commute (w k) z) ∧ ∀ s ∈ T,
    (∃ b : _ → B, (∀ i, b i ∈ 𝒜 (g - e)) ∧ ∑ i, b i * y i = s) ∧ ∀ z : Z, (∃ t : κ → Z, ∑ k, w k * t k = s * z) ∧ ∃ t : κ → Z, ∑ k, w k * t k = z * s

theorem Generates.mono {T'} (h : Generates 𝒜 r g e T w) (l : T' ⊆ T) : Generates 𝒜 r g e T' w := ⟨h.1, h.2.imp fun _ => .imp fun _ k => ⟨k.1, k.2.1, fun s m => k.2.2 s (l m)⟩⟩

theorem short (h : HasRows N) (a) : Short (N.obj a) ℓ := ⟨Gauged.eq (N.obj a) ▸ h a⟩

theorem act_act (m : s ∈ 𝒜 g) (t v) (e : a + g = b := by abel) : N.act b c t (N.act a b s v) = N.act a c (t * s) v :=
  congr($(N.act_comp (b := b) (by simpa [← e]) c t) v)

theorem act_sum {ι : Type} (I : Finset ι) (s : ι → B) (v) : N.act a b (∑ i ∈ I, s i) v = ∑ i ∈ I, N.act a b (s i) v := by simp [ModuleCat.hom_sum]

variable (N) in
abbrev mat (a b : G) (x : β → α → B) := blk fun j i => (N.act a b (x j i)).hom

variable (N) in
def kerOf (g : G) (x : β → α → B) (a : G) : ℝ := ln ℓ (mat N a (a + g) x).ker

variable (N) in
def cokerOf (g : G) (x : β → α → B) (a : G) : ℝ := co ℓ (mat N a (a + g) x).range

theorem Generates.hall (h : Generates 𝒜 r g e T w) (fin : HasRows N) (x : β → α → B) (m : ∀ j i, x j i ∈ 𝒜 g) (n : ∀ j i, x j i ∈ T) (U : Submodule R (N.obj a)) :
    letI D := Fintype.card α * ln ℓ U - Fintype.card β * ln ℓ (⨆ k, U.map (N.act a (a + g) (w k)).hom)
    D ≤ kerOf N g x a + (r + 1) * kerOf N g x (a + e) ∧ D ≤ kerOf N g x a + (r + 1) * cokerOf N g x (a - e) := by
  classical
  have := short fin
  obtain ⟨Z, y, central, good, gen⟩ := h.out
  choose socle gen using fun j i => gen (x j i) (n j i)
  have card : (#(univ.image y) : ℝ) ≤ r + 1 := mod_cast card_image_le.trans (card_fin _).le
  have comm a k (z : Z) v : N.act (a + e) (a + e + g) (w k) (N.act a (a + e) z v) = N.act (a + g) (a + e + g) z (N.act a (a + g) (w k) v) := by
    rw [act_act (good z).1, act_act (h.mem k), (good z).2 k]
  constructor
  · refine (shrink_sub ℓ (fun k => (N.act a (a + g) (w k)).hom) (fun k => (N.act (a + e) (a + e + g) (w k)).hom) (fun j i => (N.act _ _ (x j i)).hom) (fun j i => (N.act _ _ (x j i)).hom)
      (fun z : Z => (N.act _ _ z).hom) (fun z => (N.act _ _ z).hom) (univ.image y) (comm a) (fun j i z => (gen j i z).1.imp fun t k v => ?_) (fun j i v z => ?_) U).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right card (submoduleLength_nonneg ..)))
    · rw [act_act (good z).1, ← k, act_sum]; exact sum_congr rfl fun k _ => (act_act (good _).1 _ _).symm
    · obtain ⟨b, -, k⟩ := socle j i
      rw [← k, act_sum]; exact sum_eq_zero fun k n => by rw [← act_act (b := a + e) (good _).1, z _ (mem_image_of_mem y n), _root_.map_zero]
  obtain ⟨a, rfl⟩ : ∃ b, b + e = a := ⟨_, sub_add_cancel ..⟩
  set T := ⨆ k, U.map (N.act (a + e) (a + e + g) (w k)).hom
  have key := (shrink_quot ℓ (fun k => (N.act a (a + g) (w k)).hom) (fun k => (N.act (a + e) (a + e + g) (w k)).hom) (fun j i => (N.act _ _ (x j i)).hom)
    (fun j i => (N.act _ _ (x j i)).hom) (fun z : Z => (N.act _ _ z).hom) (fun z => (N.act _ _ z).hom) (univ.image y) (comm a) (fun j i z => (gen j i z).2.imp fun t k v => by
      rw [act_act (m j i), ← k, act_sum]
      exact sum_congr rfl fun k _ => by rw [act_act (h.mem k), (good _).2 k]) (fun j i v T z => by
      obtain ⟨b, mem, k⟩ := socle j i
      rw [← k, act_sum]; exact sum_mem fun k n => by rw [← central, ← act_act (b := a + g) (mem k)]; exact z _ (mem_image_of_mem y n) _) T).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right card (co_nonneg ..)))
  have le : U ≤ ⨅ k, T.comap (N.act (a + e) (a + e + g) (w k)).hom := le_iInf fun k => map_le_iff_le_comap.1 (le_iSup_of_le k le_rfl)
  rw [co_range, co, co] at key
  rw [add_sub_cancel_right, cokerOf, kerOf]
  linarith only [key, mul_le_mul_of_nonneg_left (length_mono_of_le ℓ le) (Fintype.card α).cast_nonneg]

theorem ker_pack {μ : Type} [Fintype μ] [DecidableEq μ] (fin : HasRows N) (u : Matrix μ μ ℚ →+* B) (zero : ∀ m, u m ∈ 𝒜 0) (X : μ → μ → β → α → B) (m : ∀ p q j i, X p q j i ∈ 𝒜 g)
    (comm : ∀ m p q j i, Commute (u m) (X p q j i)) :
    Fintype.card μ * kerOf N g (fun j i => ∑ p, ∑ q, u (.single p q 1) * X p q j i) a ≤ ln ℓ (blk fun p q => mat N a (a + g) (X p q)).ker := by
  have := short fin
  have mul m p q l : u (.single m p 1) * u (.single q l 1) = if p = q then u (.single m l 1) else 0 := by rw [← map_mul]; split <;> simp [*]
  let σ : (μ → α → N.obj a) →ₗ[R] μ → α → N.obj a := blk fun p m => (N.act a a (u (.single m p 1))).hom.compLeft α
  have val v p i : σ v p i = ∑ m, N.act a a (u (.single m p 1)) (v m i) := by simp [σ]
  have inv v : σ (σ v) = v := funext₂ fun p i => by
    simp only [val, map_sum, act_act (zero _) _ _ (add_zero a), mul]
    rw [sum_comm, sum_eq_single p (by simp +contextual [eq_comm (a := p)]) (by simp), ← act_sum]
    simp [← map_sum, Matrix.sum_single_one]
  rw [kerOf, ← length_pi_eq_card_mul₂]
  refine (length_le_length_add_length_ker ℓ σ (T := (blk fun p q => mat N a (a + g) (X p q)).ker) fun v h => funext₂ fun p j => ?_).trans
    (by simp [LinearMap.ker_eq_bot_of_injective (Function.Involutive.injective inv)])
  have z l : ∑ i, ∑ q, N.act a (a + g) (X p q j i * u (.single l q 1)) (v l i) = 0 := by
    have := congrArg (N.act (a + g) (a + g) (u (.single l p 1))) ((blk_apply ..).symm.trans (congrFun (h l trivial) j))
    rw [Pi.zero_apply, _root_.map_zero, map_sum] at this
    refine .trans (sum_congr rfl fun i _ => ?_) this
    rw [act_act (g := g) (sum_mem fun _ _ => sum_mem fun _ _ => zero_add g ▸ SetLike.mul_mem_graded (zero _) (m ..)), ← act_sum, sum_comm]
    simp only [mul_sum, ← mul_assoc, mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]; simp only [(comm ..).eq]
  simp only [blk_apply, Finset.sum_apply, val, map_sum, act_act (zero _) _ _ (add_zero a)]
  rw [sum_comm, sum_congr rfl fun _ _ => sum_comm, sum_comm]; exact sum_eq_zero fun l _ => z l

variable (R α β) in
theorem Generates.exists_generic (h : Generates 𝒜 r g e T w) (𝒞 : Subring B) (zero : ∀ c : 𝒞, c.1 ∈ 𝒜 0)
    (units : ∀ (μ ι : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] [Finite ι] (s : ι → B), (∀ i, s i ∈ Set.range w ∨ s i ∈ 𝒞) → ∃ u : Matrix μ μ ℚ →+* 𝒞, ∀ m i, Commute (u m).1 (s i))
    {ε : ℝ} (pos : 0 < ε) : ∃ c : β → α → κ → 𝒞, ∀ {N : GrMod 𝒜 (ModuleCat.{0} R)} {α' β' : Type} [Fintype α'] [Fintype β'] {n : ℕ} (x : β' → α' → B),
      HasRows N → 0 < n → Fintype.card α' = n * Fintype.card α → Fintype.card β' = n * Fintype.card β → (∀ j i, x j i ∈ 𝒜 g) → (∀ j i, x j i ∈ T) → ∀ a,
        letI D := n * (kerOf N g (fun j i => ∑ k, c j i k * w k) a - ε * ln ℓ (⊤ : Submodule R (N.obj a)))
        D ≤ kerOf N g x a + (r + 1) * kerOf N g x (a + e) ∧ D ≤ kerOf N g x a + (r + 1) * cokerOf N g x (a - e) := by
  classical
  let C : Subring B := 𝒞 ⊓ .centralizer (.range w)
  let entry (c : β → α → κ → C) (j i) := ∑ k, (c j i k).1 * w k
  have deg (c : C) : c.1 ∈ 𝒜 0 := zero ⟨_, c.2.1⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (Fintype.card α)
  have _i (i : Subtype (HasRows (𝒜 := 𝒜) (R := R))) := short i.2
  obtain ⟨c, main⟩ := exists_wong_hall ℓ (ι := Subtype (HasRows (𝒜 := 𝒜) (R := R)) × G) (A := fun i => α → i.1.1.obj i.2) (B := fun i => β → i.1.1.obj (i.2 + g)) (Λ := R)
    inferInstance inferInstance (fun i => .mk' (fun c => mat i.1.1 i.2 (i.2 + g) (entry c)) fun _ _ => LinearMap.ext fun _ => funext fun _ => by
      simp [entry, add_mul, sum_add_distrib]) (fun l : β × α × κ => fun j i k => if j = l.1 then if i = l.2.1 then if k = l.2.2 then 1 else 0 else 0 else 0) (fun μ _ _ X => by
      obtain ⟨u, comm⟩ := units μ (κ ⊕ μ × μ × β × α × κ) (Sum.elim w fun (p, q, j, i, k) => X p q j i k) (Sum.rec (fun k => .inl ⟨k, rfl⟩) fun _ => .inr (X ..).2.1)
      refine ⟨fun j i k => ∑ p, ∑ q, ⟨u (.single p q 1), (u _).2, Set.forall_mem_range.2 fun k => (comm _ (.inl k)).symm⟩ * X p q j i k, fun N =>
        le_of_eq_of_le (congrArg (_ * kerOf N.1.1 g · N.2) (funext₂ fun j i => ?_)) (ker_pack N.1.2 (𝒞.subtype.comp u) (fun _ => zero _) (fun p q => entry (X p q))
          (fun _ _ _ _ => sum_mem fun _ _ => zero_add g ▸ SetLike.mul_mem_graded (deg _) (h.mem _))
          fun m p q j i => .sum_right _ _ _ fun k _ => (comm m (.inr (p, q, j, i, k))).mul_right (comm m (.inl k)))⟩
      simp only [entry, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm) δ0
  refine ⟨fun j i k => ⟨_, (c j i k).2.1⟩, fun {N α' β' _ _ n} x fin n0 ea eb m mem a => ?_⟩
  have := short fin
  replace n0 : (0 : ℝ) < n := mod_cast n0
  have key {D} (l : ∀ U : Submodule R (N.obj a), Fintype.card α' * ln ℓ U - Fintype.card β' * ln ℓ (⨆ k, U.map (N.act a (a + g) (w k)).hom) ≤ D) :
      n * (kerOf N g (entry c) a - ε * ln ℓ (⊤ : Submodule R (N.obj a))) ≤ D := by
    rw [← le_div_iff₀' n0, sub_le_iff_le_add]
    refine (main (⟨N, fin⟩, a) (D / n) fun U => ?_).trans (add_le_add le_rfl ?_); swap
    · dsimp only; rw [length_top_pi_eq_card_mul, mul_left_comm, ← mul_assoc]; exact mul_le_mul_of_nonneg_right small.le (submoduleLength_nonneg ..)
    dsimp only at U ⊢
    specialize l (⨆ i, U.map (.proj i))
    rw [ea, eb, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_sub, ← le_div_iff₀' n0, sub_le_iff_le_add', ← length_pi_eq_card_mul₂, ← length_pi_eq_card_mul₂] at l
    refine (l.trans (add_le_add (length_mono_of_le ℓ ?_) le_rfl)).trans' (length_mono_of_le ℓ fun v m i _ => mem_iSup_of_mem i ⟨v, m, rfl⟩)
    simp only [← iSup_map_single, Submodule.map_iSup, iSup_le_iff]
    rintro j k i _ ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩
    refine mem_iSup_of_mem (j, i, k) ⟨v, m, funext fun j' => ?_⟩
    rw [AddMonoidHom.mk'_apply, blk_apply, sum_eq_single i (by simp +contextual [entry]) (by simp)]
    by_cases e : j' = j <;> simp [entry, e, apply_ite Subtype.val, -map_sum]
  exact ⟨key fun U => (h.hall fin x m mem U).1, key fun U => (h.hall fin x m mem U).2⟩

end FormsAsCovers.Summit.Robustness.Exact
