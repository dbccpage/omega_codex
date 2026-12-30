import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology
variable {I α κ : Type} {ι : α → Type} [∀ a, Finite (ι a)] [Finite κ] {𝒰 : Ultrafilter I} {K K' K'' : I → Lin}
  [∀ i, Tensor (K i)] [∀ i, Tensor (K' i)] [∀ i, Tensor (K'' i)]

variable (𝒰 K K' ι) in
def Internal : Families fun _ : (∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)) => FieldUltraproduct 𝒰 K' where
  Mem {κ} _ E := ∃ e : ∀ i, (∀ a, (K i).Sub (ι a)) → (K' i).Sub κ, ∀ X : ∀ a i, (K i).Sub (ι a), (∀ a, HasLim (X a)) →
    (HasLim fun i => e i (X · i)) ∧ E (fun a => ulim 𝒰 (X a)) = ulim 𝒰 fun i => e i (X · i)
  top := ⟨fun _ _ => ⊤, fun _ _ => ⟨inferInstance, ultralimit_top₂.symm⟩⟩
  inf := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨fun i B => e i B ⊓ e' i B, fun X s => by
    obtain ⟨_, a⟩ := h X s; obtain ⟨_, b⟩ := h' X s; exact ⟨inferInstance, by simp [a, b]⟩⟩
  map {_ _ _ _ f _} := fun ⟨e, h⟩ => ⟨fun i B => (e i B).map f, fun X s => by obtain ⟨_, a⟩ := h X s; exact ⟨inferInstance, by simp [a]⟩⟩
  comap {_ _ _ _ f _} := fun ⟨e, h⟩ => ⟨fun i B => (e i B).comap f, fun X s => by obtain ⟨_, a⟩ := h X s; exact ⟨inferInstance, by simp [a]⟩⟩

def InternalReal (f : (∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)) → ℝ) : Prop :=
  ∃ e : ∀ i, (∀ a, (K i).Sub (ι a)) → ℝ, ∀ X : ∀ a i, (K i).Sub (ι a), (∀ a, HasLim (X a)) →
    Tendsto (fun i => e i (X · i)) 𝒰 (𝓝 (f fun a => ulim 𝒰 (X a)))

section
variable {E E' : (∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)) → (FieldUltraproduct 𝒰 K').Sub κ} {f g : (∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)) → ℝ}

theorem Internal.var (a : α) : Internal ι 𝒰 K K fun B => B a := ⟨fun _ B => B a, fun _ s => ⟨s a, rfl⟩⟩

theorem Internal.const (Y : (FieldUltraproduct 𝒰 K').Sub κ) : Internal ι 𝒰 K K' fun _ => Y :=
  let ⟨X, s, e⟩ := exists_ultralimit_eq Y; ⟨fun i _ => X i, fun _ _ => ⟨s, e.symm⟩⟩

protected theorem Internal.perm (p) : Internal ι 𝒰 K K' E → Internal ι 𝒰 K K' fun B => perm p (E B) :=
  fun ⟨e, h⟩ => ⟨fun i B => perm p (e i B), fun X s => by obtain ⟨_, a⟩ := h X s; exact ⟨inferInstance, by simp [a]⟩⟩

theorem Internal.fEmb (σ : ∀ i, SitedFieldEmbedding (K' i) (K'' i)) : Internal ι 𝒰 K K' E → Internal ι 𝒰 K K'' fun B => SitedFieldEmbedding.uprod 𝒰 σ (E B) :=
  fun ⟨e, h⟩ => ⟨fun i B => σ i (e i B), fun X s => by obtain ⟨_, a⟩ := h X s; exact ⟨inferInstance, by simp [a]⟩⟩

theorem Internal.point (x : ∀ i, Point (K' i) (K'' i)) : Internal ι 𝒰 K K' E → Internal ι 𝒰 K K'' fun B => Point.uprod 𝒰 x (E B) :=
  fun ⟨e, h⟩ => ⟨fun i B => x i (e i B), fun X s => by obtain ⟨_, a⟩ := h X s; exact ⟨inferInstance, by simp [a]⟩⟩

namespace InternalReal

theorem const (c : ℝ) : InternalReal fun _ : ∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a) => c := ⟨fun _ _ => c, fun _ _ => tendsto_const_nhds⟩

protected theorem rk : Internal ι 𝒰 K K' E → InternalReal fun B => rk (E B) :=
  fun ⟨e, h⟩ => ⟨fun i B => rk (e i B), fun X s => by obtain ⟨_, a⟩ := h X s; simp only [a]; exact tendsto_rk_ultralimit 𝒰 _⟩

theorem comp₂ {φ : ℝ × ℝ → ℝ} (c : Continuous φ) : InternalReal f → InternalReal g → InternalReal fun B => φ (f B, g B) :=
  fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨fun i B => φ (e i B, e' i B), fun X s => (c.tendsto _).comp ((h X s).prodMk_nhds (h' X s))⟩

protected theorem add : InternalReal f → InternalReal g → InternalReal fun B => f B + g B := comp₂ continuous_add
protected theorem sub : InternalReal f → InternalReal g → InternalReal fun B => f B - g B := comp₂ continuous_sub
protected theorem mul : InternalReal f → InternalReal g → InternalReal fun B => f B * g B := comp₂ continuous_mul
protected theorem max : InternalReal f → InternalReal g → InternalReal fun B => max (f B) (g B) := comp₂ continuous_max
protected theorem min : InternalReal f → InternalReal g → InternalReal fun B => min (f B) (g B) := comp₂ continuous_min
protected theorem abs (h : InternalReal f) : InternalReal fun B => |f B| := comp₂ continuous_fst.abs h h

protected theorem exc (h : Internal ι 𝒰 K K' E) (h' : Internal ι 𝒰 K K' E') : InternalReal fun B => exc (E B) (E' B) :=
  .sub (.rk (Families.sup _ h h')) (.rk h')

protected theorem dist (h : Internal ι 𝒰 K K' E) (h' : Internal ι 𝒰 K K' E') : InternalReal fun B => dist (E B) (E' B) :=
  .add (.exc h h') (.exc h' h)

end InternalReal
end

macro "internal" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact InternalReal.const _ | exact Internal.const _ | exact Internal.var _
  | apply InternalReal.rk | apply InternalReal.exc | apply InternalReal.dist | apply InternalReal.add | apply InternalReal.sub
  | apply InternalReal.mul | apply InternalReal.max | apply InternalReal.min | apply InternalReal.abs
  | apply Internal.perm | apply Internal.fEmb | apply Internal.point
  | apply Families.inf | apply Families.sup | apply Families.map | apply Families.comap | apply Families.prod | apply Families.reindex
  | apply Families.left | apply Families.right | apply Families.pow | apply Families.tens | (apply Families.pi; intro)
  | (apply Families.sigma; intro) | (apply Families.inter; intro) | (apply Families.finsetInf; intro _ _) | (apply Families.finsetSup; intro _ _))

variable [Unbounded (𝒰 : Filter I)] {C : Type*} [Countable C] {f : C → (∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)) → ℝ}

theorem exists_splice_le (h : ∀ c, InternalReal (f c)) {T : Type*} [Countable T] (X : T → ∀ a i, (K i).Sub (ι a)) [∀ t a, HasLim (X t a)]
    (near : ∀ s : Finset C, ∀ ε > 0, ∃ t, ∀ c ∈ s, f c (fun a => ulim 𝒰 (X t a)) < ε) :
    ∃ q : I → T, ∀ c, f c (fun a => ulim 𝒰 fun i => X (q i) a i) ≤ 0 := by
  classical
  choose e t using h
  have : Nonempty T := (near ∅ 1 one_pos).nonempty
  obtain ⟨q, hq⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => T) (p := fun (c : C × ℕ) i u => e c.1 i (X u · i) ≤ 1 / (c.2 + 1)) fun s => by
    obtain ⟨u, l⟩ := near (s.image Prod.fst) _ (Nat.one_div_pos_of_nat (n := s.sup Prod.snd))
    refine (s.eventually_all.2 fun c m => (t c.1 (X u) inferInstance).eventually_le_const ?_).mono fun _ h => ⟨u, h⟩
    exact (l _ (s.mem_image_of_mem _ m)).trans_le (Nat.one_div_le_one_div (Finset.le_sup m))
  exact ⟨q, fun c => ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n =>
    le_of_tendsto (t c (fun a i => X (q i) a i) fun a => .splice (X · a) q) (hq (c, n))⟩

theorem FieldUltraproduct.saturated_in (P : α → ∀ i, Class (K i)) (h : ∀ c, InternalReal (f c))
    (near : ∀ s : Finset C, ∀ ε > 0, ∃ B, (∀ a, Class.uprod 𝒰 (P a) (B a)) ∧ ∀ c ∈ s, f c B < ε) :
    ∃ B, (∀ a, Class.uprod 𝒰 (P a) (B a)) ∧ ∀ c, f c B ≤ 0 := by
  choose B b l using fun t : Finset C × ℕ => near t.1 _ (Nat.one_div_pos_of_nat (n := t.2))
  choose X _ p e using b
  obtain ⟨q, hq⟩ := exists_splice_le h X fun s ε pos =>
    let ⟨n, d⟩ := exists_nat_one_div_lt pos; ⟨(s, n), fun c m => by simpa only [e] using (l (s, n) c m).trans d⟩
  exact ⟨_, fun a => ⟨_, .splice (X · a) q, fun _ => p .., rfl⟩, hq⟩

theorem FieldUltraproduct.saturated (h : ∀ c, InternalReal (f c)) (near : ∀ s : Finset C, ∀ ε > 0, ∃ B, ∀ c ∈ s, f c B < ε) : ∃ B, ∀ c, f c B ≤ 0 := by
  simpa using saturated_in (fun _ _ => ⊤) h (by simpa using near)

theorem FieldUltraproduct.exists_ranks [∀ i, Complete (K i)] (F : α → ∀ i, SubField (K i)) (S : α → Set Site) {κ : C → Type} [∀ c, Finite (κ c)]
    (E : ∀ c, (∀ a, (FieldUltraproduct 𝒰 K).Sub (ι a)) → (FieldUltraproduct 𝒰 K').Sub (κ c)) (r : C → ℝ) (h : ∀ c, Internal ι 𝒰 K K' (E c))
    (near : ∀ s : Finset C, ∀ ε > 0, ∃ B, (∀ a, SubField.uprod 𝒰 (F a) (B a) ∧ On (S a) (B a)) ∧ ∀ c ∈ s, |rk (E c B) - r c| < ε) :
    ∃ B, (∀ a, SubField.uprod 𝒰 (F a) (B a) ∧ On (S a) (B a)) ∧ ∀ c, rk (E c B) = r c := by
  simpa [Class.uprod_inf_on, sub_eq_zero] using saturated_in (f := fun c B => |rk (E c B) - r c|) (fun a i => (F a i).toClass ⊓ On (S a))
    (fun c => by have := h c; internal) (by simpa [Class.uprod_inf_on] using near)

example (σ : ∀ i, SitedFieldEmbedding (K i) (K i)) (Y : (FieldUltraproduct 𝒰 K).Sub κ) (g) : InternalReal fun B : ℕ → (FieldUltraproduct 𝒰 K).Sub κ =>
    dist (SitedFieldEmbedding.uprod 𝒰 σ (B 0 ⊔ Y)) (perm g (B 1)) - 2 * rk ((B 2).tens Y) := by internal

end Maass
