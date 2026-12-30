import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.MatrixUnits

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open RamanujanBound.DeFinettiTheory (stable stable_graph)

variable {N N' : Lin} {A : Type} [Ring A] (ρ : A →+* Op N) {ι κ : Type}

def IsNull [Fintype ι] (X : N.Sub ι) : Prop := ∃ (κ : Type) (_ : Fintype κ) (M : κ → ι → A), X = Op.null fun k i => ρ (M k i)

namespace IsNull
variable {ρ} [Fintype ι] [Fintype κ] {X Y : N.Sub ι}

theorem inf : IsNull ρ X → IsNull ρ Y → IsNull ρ (X ⊓ Y) := by
  rintro ⟨_, _, M, rfl⟩ ⟨_, _, M', rfl⟩; exact ⟨_, inferInstance, Sum.elim M M', by ext; simp⟩

theorem comap (f : Mat κ ι) : IsNull ρ X → IsNull ρ (X.comap f) := by
  rintro ⟨_, _, M, rfl⟩; exact ⟨_, inferInstance, fun k j => ∑ i, M k i * f.row i j, by ext; simp [Mat.app_eq_sum, Finset.sum_comm (γ := κ)]⟩

theorem bot : IsNull ρ (⊥ : N.Sub ι) := by
  classical exact ⟨ι, inferInstance, fun k i => if k = i then 1 else 0, by ext; simp [DFunLike.ite_apply, funext_iff]⟩

end IsNull

def formula : Class N where
  Mem {ι} _ Y := ∃ (α : Type) (_ : Fintype α) (f : Mat α ι) (X : _), IsNull ρ X ∧ Y = X.map f
  top {ι} _ := have := Fintype.ofFinite ι; ⟨ι, this, 1, _, .comap (0 : Mat ι ι) .bot, by simp⟩
  inf := by
    rintro ι _ _ _ ⟨α, _, f, X, x, rfl⟩ ⟨β, _, g, Y, y, rfl⟩; have := Fintype.ofFinite ι
    refine ⟨_, _, f.comp .fst, _, ((x.comap .fst).inf (y.comap .snd)).inf (.comap (g.comp .snd - f.comp .fst) .bot), ?_⟩
    rw [← map_inf_comap, ← Lin.Sub.map_map]; congr 1; ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero, and_assoc]
  map := by rintro ι κ _ _ g _ ⟨α, _, f, X, x, rfl⟩; exact ⟨α, _, _, X, x, Lin.Sub.map_map ..⟩
  comap := by
    rintro ι κ _ _ g _ ⟨α, _, f, X, x, rfl⟩; have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    refine ⟨_, _, .fst, _, (x.comap .snd).inf (.comap (f.comp .snd - g.comp .fst) .bot), ?_⟩
    ext; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero]

theorem formula_graph (x : A) : formula ρ (ρ x).graph :=
  ⟨_, inferInstance, 1, _, ⟨Unit, inferInstance, fun _ => Sum.elim (fun _ => x) fun _ => -1, by
    ext; rw [Op.mem_null]; simp [mem_graph, add_neg_eq_zero]⟩, (Lin.Sub.map_one _).symm⟩

theorem map_null [Fintype ι] [Fintype κ] (φ : Hom N N') (M : κ → ι → Op N) : φ (Op.null M) = Op.null fun k i => (M k i).map φ := by
  simp [Op.null]

variable [Ranked N]

structure Pure (a : Op N) (Z : N.Sub Unit) : Prop where
  keeps : Keeps a Z
  ker : rk (Z ⊓ a.ker) = rk Z * rk a.ker
  range : rk (Z ⊓ a.range) = rk Z * ‖a‖

theorem rk_inf_img_ker {q f g : Op N} {Z} (a : q * f = 0) (b : q * g = g) (p : Pure g Z) (r : Pure (f + g) Z) :
    rk (Z ⊓ img f g.ker) = rk Z * rk (img f g.ker) := by
  have a' x : q (f x) = 0 := DFunLike.congr_fun a x
  have b' x : q (g x) = g x := DFunLike.congr_fun b x
  have k : Keeps f Z := by simpa using r.keeps.add p.keeps.neg
  have e : g.ker ⊓ f.ker = (f + g).ker := Lin.Sub.ext fun v => by
    simp only [mem_inf, Op.mem_ker, Op.add_apply]
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    have : g (v ()) = 0 := by simpa [a', b'] using congrArg q h
    simpa [this] using h
  have h₁ := rk_ker_add_img f g.ker
  have h₂ := rk_ker_add_img f (Z ⊓ g.ker)
  have h₃ : rk (img f (Z ⊓ g.ker)) ≤ rk (Z ⊓ img f g.ker) := rk_mono (le_inf ((img_mono inf_le_left).trans k) (img_mono inf_le_right))
  have h₄ := rk_ker_add_img q (Z ⊓ (f + g).range)
  have h₅ := rk_ker_add_img g Z
  have h₆ : rk (img g Z) ≤ rk (img q (Z ⊓ (f + g).range)) := rk_mono <| le_trans (by rw [← img_mul, mul_add, a, b, zero_add])
    (img_mono (le_inf r.keeps img_le_range))
  have h₇ : rk (Z ⊓ img f g.ker) ≤ rk (Z ⊓ (f + g).range ⊓ q.ker) := rk_mono fun v m => by
    obtain ⟨x, z, e⟩ := mem_img.1 m.2
    exact ⟨⟨m.1, Op.mem_range.2 ⟨x, by simp [Op.mem_ker.1 z, e]⟩⟩, Op.mem_ker.2 (e ▸ a' x)⟩
  rw [inf_assoc] at h₂; rw [e] at h₁ h₂
  simp only [p.ker, r.ker, r.range, Op.rk_ker] at h₁ h₂ h₄ h₅
  rw [show rk (img f g.ker) = ‖f + g‖ - ‖g‖ by linarith]; linarith

theorem rk_inf_formula [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (E : MatrixUnits (Option (κ ⊕ ι)) (Op N)) {M : κ → ι → Op N}
    (c : ∀ a b k i, Commute (E.e a b) (M k i)) {B : Subring (Op N)} (e : ∀ a b, E.e a b ∈ B) (m : ∀ k i, M k i ∈ B) {Z}
    (p : ∀ a ∈ B, Pure a Z) (f : Mat ι Unit) : rk (Z ⊓ (Op.null M).map f) = rk Z * rk ((Op.null M).map f) := by
  have c' a b k i x : M k i (E.e a b x) = E.e a b (M k i x) := DFunLike.congr_fun (c a b k i).eq.symm x
  have k a b : Keeps (E.e a b) ((Op.null M).map f) := stable_iff_keeps.1 ((stable _).map (Op.null_mem fun k i => stable_graph.2 (c ..)))
  let F : Op N := ∑ i, (f.row () i : Op N) * E.e none (some (.inr i))
  have mF : F ∈ B := sum_mem fun i _ => mul_mem (intCast_mem ..) (e ..)
  have mg : Op.flat E.e M ∈ B := sum_mem fun _ _ => mul_mem (e ..) (sum_mem fun _ _ => mul_mem (m ..) (e ..))
  have eq : (Op.null M).map f ⊓ (E.e none none).range = img F (Op.flat E.e M).ker := Lin.Sub.ext fun v => by
    rw [mem_inf, Op.mem_range_idem (by simp [E.mul])]
    simp only [Lin.Sub.mem_map, Op.mem_null, mem_img, Op.mem_ker, Op.flat, Op.sum_apply, Op.mul_apply, F, unit_fun_eq, Mat.app_eq_sum]
    refine ⟨fun ⟨⟨x, z, e⟩, q⟩ => ⟨∑ i, E.e (some (.inr i)) none (x i), ?_, ?_⟩, fun ⟨w, z, e⟩ => ⟨⟨fun i => E.e none (some (.inr i)) w, fun k => ?_, ?_⟩, ?_⟩⟩
    · exact Finset.sum_eq_zero fun k _ => by simpa [c', apply_ite] using congrArg (E.e (some (.inl k)) none) (z k)
    · rw [← q, ← e]; simp
    · simpa [c'] using congrArg (E.e none (some (.inl k))) z
    · simpa using e
    · rw [← e]; simp
  rw [E.rk_corner (fun a b => (p _ (e a b)).keeps.inf (k a b)) none, E.rk_corner k none, inf_assoc, eq,
    rk_inf_img_ker (q := 1 - E.e none none) (Op.ext fun x => by simp [F]) (Op.ext fun x => by simp [Op.flat]) (p _ mg) (p _ (add_mem mF mg))]
  ring

end FormsAsCovers.Tuples.Stab
