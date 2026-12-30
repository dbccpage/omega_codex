import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Defs

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Numbers
open Filter Finset fwdDiff
variable {M M' : Weights} {G : Type} [AddCommMonoid G] {f g : M.Λ → ℝ}

def move (a : G) : Module.End ℝ (G → ℝ) := .funLeft ℝ ℝ (· + a)

@[simp] theorem move_apply (a b : G) (f) : move a f b = f (b + a) := rfl

theorem move_add (a b : G) : move (a + b) = move a * move b := by ext; simp [add_assoc]
theorem move_comm (a b : G) : Commute (move a) (move b) := by rw [commute_iff_eq, ← move_add, add_comm, move_add]

theorem diff_pow (μ a : G) (n : ℕ) (f) : ((move μ - 1) ^ n) f a = ∑ k ∈ range (n + 1), (-1) ^ (n - k) * n.choose k * f (a + k • μ) := by
  rw [Module.End.pow_apply]; exact (fwdDiff_iter_eq_sum_shift μ f n a).trans (by simp)

variable (M) in
def poly : Submodule ℝ (M.Λ → ℝ) := ⨅ μ : M.nef, (move μ.1).maxGenEigenspace 1

theorem mem_poly : f ∈ poly M ↔ ∀ μ : M.nef, ∃ n : ℕ, ∀ a, ((move μ.1 - 1) ^ n) f a = 0 := by simp [poly, funext_iff]

theorem poly_comp (h : f ∈ poly M) (m : M'.Map M) (o) : (fun a => f (o + m.φ a)) ∈ poly M' := mem_poly.2 fun μ =>
  (mem_poly.1 h (m.up μ)).imp fun n h a => by simpa [diff_pow, add_assoc] using h (o + m.φ a)

theorem poly_move (h : f ∈ poly M) (o) : move o f ∈ poly M := by convert poly_comp h (.id M) o using 2; simp [Weights.Map.id, add_comm]

variable (M) in
def large : Filter M.Λ := ⨅ x, 𝓟 {a | a + x ∈ M.nef}

theorem large_basis : (large M).HasBasis (fun _ => True) fun x => {a | a + x ∈ M.nef} := hasBasis_iInf_principal fun x y => by
  obtain ⟨c, h, k⟩ := M.exists_nef (y - x)
  refine ⟨x - c, fun a m => ?_, fun a m => ?_⟩ <;> rw [Set.mem_ofPred] at m ⊢
  · convert add_mem m h using 1; abel
  · convert add_mem m k using 1; abel

instance : (large M).NeBot := large_basis.neBot_iff.2 fun {x} _ => ⟨-x, by simp⟩

theorem large_add (x) : ∀ᶠ a in large M, a + x ∈ M.nef := large_basis.mem_of_mem trivial
theorem large_nef : ∀ᶠ a in large M, a ∈ M.nef := by simpa using large_add (M := M) 0

theorem poly_ext (h : f ∈ poly M) (k : g ∈ poly M) (e : ∀ᶠ a in large M, f a = g a) : f = g := funext fun a => by
  obtain ⟨x, -, e⟩ := large_basis.eventually_iff.1 e
  obtain ⟨μ, m, l⟩ := M.exists_nef (a + x)
  obtain ⟨n, z⟩ := mem_poly.1 (sub_mem h k) ⟨μ, m⟩
  have (k : ℕ) : f (a + (k + 1) • μ) = g (a + (k + 1) • μ) := e (by rw [Set.mem_ofPred]; convert add_mem l (nsmul_mem m k) using 1; module)
  specialize z a
  rw [diff_pow, sum_range_succ'] at z
  simpa [this, sub_eq_zero] using z

theorem exists_poly {f : M.nef → ℝ} (h : ∀ (μ : M.nef) n (s : Fin n → M.S), M.IsNet μ s → ((move μ - 1) ^ n) f = 0) :
    ∃ g ∈ poly M, ∀ a : M.nef, g a = f a := by
  obtain ⟨V, v⟩ : ∃ V : Submodule ℝ (M.nef → ℝ), ∀ f, f ∈ V ↔ ∀ (μ : M.nef) n (s : Fin n → M.S), M.IsNet μ s → ((move μ - 1) ^ n) f = 0 :=
    ⟨⨅ (μ : M.nef) (n) (s : Fin n → M.S) (_ : M.IsNet μ s), LinearMap.ker ((move μ - 1) ^ n), by simp⟩
  let : Ring (Module.End ℝ V) := Module.End.instRing (N₁ := V)
  have st (a : M.nef) (f) (m : f ∈ V) : move a f ∈ V := by
    rw [v] at m ⊢
    intro μ n s k
    rw [← Module.End.mul_apply, ((move_comm μ a).sub_left (.one_left _)).pow_left n, Module.End.mul_apply, m μ n s k, map_zero]
  let T (a : M.nef) : Module.End ℝ V := (move a).restrict (st a)
  have ap (a f b) : (T a f).1 b = f.1 (b + a) := rfl
  have ad (a b) : T (a + b) = T a * T b := by ext; simp [ap, add_assoc]
  have pw (μ) (n : ℕ) (f) : (((T μ - 1) ^ n) f).1 = ((move μ - 1) ^ n) f := by
    induction n generalizing f with
    | zero => rfl
    | succ n k => exact k _
  have nil (μ : M.nef) : IsNilpotent (T μ - 1) := by
    suffices ∀ μ ∈ AddSubmonoid.closure _, ∃ m, IsNilpotent (T ⟨μ, m⟩ - 1) from (this _ (M.nef_le μ.2)).2
    intro μ m
    induction m using AddSubmonoid.closure_induction with
    | mem μ m =>
      obtain ⟨n, s, m⟩ := m
      refine ⟨M.net_nef m, n, LinearMap.ext fun ⟨f, k⟩ => Subtype.ext ((pw ..).trans ?_)⟩
      exact (v f).1 k _ n s m
    | zero => exact ⟨zero_mem _, 1, by ext f a; exact sub_eq_zero.2 (congrArg f.1 (add_zero a))⟩
    | add μ ν _ _ h k =>
      obtain ⟨m, h⟩ := h; obtain ⟨n, k⟩ := k
      have c : Commute (T ⟨μ, m⟩ - 1) (T ⟨ν, n⟩ - 1) :=
        .sub_left (.sub_right (by rw [commute_iff_eq, ← ad, add_comm, ad]) (.one_right _)) (.one_left _)
      refine ⟨add_mem m n, ?_⟩
      convert Commute.isNilpotent_add (.mul_right (.add_left (.refl _) c.symm) (.add_left c (.refl _))) (c.isNilpotent_add h k) (c.isNilpotent_mul_right h) using 1
      exact (congrArg (· - 1) (ad ⟨μ, m⟩ ⟨ν, n⟩)).trans (by noncomm_ring)
  have bij (a) : Function.Bijective (T a) := (Module.End.isUnit_iff _).1 (by simpa using (nil a).isUnit_add_one)
  lift f to V using (v f).2 h
  have (y : M.Λ) : ∃ g, ∀ a b : M.nef, b.1 = y + a → T a g = T b f := by
    obtain ⟨c, m, n⟩ := M.exists_nef y
    obtain ⟨g, e⟩ := (bij ⟨c, m⟩).2 (T ⟨_, n⟩ f)
    refine ⟨g, fun a b k => (bij ⟨c, m⟩).1 ?_⟩
    rw [← Module.End.mul_apply, ← ad, add_comm, ad, Module.End.mul_apply, e]
    simp only [← Module.End.mul_apply, ← ad]; congr 2; ext; simp only [AddSubmonoid.coe_add, k]; abel
  choose g e using this
  have sh (y) (c : M.nef) : g (y + c) = T c (g y) := by
    obtain ⟨a, m, n⟩ := M.exists_nef (y + c)
    refine (bij ⟨a, m⟩).1 ?_
    rw [e _ _ ⟨_, n⟩ rfl, ← Module.End.mul_apply, ← ad, e y _ ⟨_, n⟩ (by push_cast; abel)]
  refine ⟨fun y => (g y).1 0, mem_poly.2 fun μ => (nil μ).imp fun n z a => ?_, fun a => by simpa [ap] using congr($(e a 0 a (by simp)).1 0)⟩
  have := congr($(pw μ n (g a)) 0)
  rw [z, diff_pow] at this
  simp only [diff_pow, ← AddSubmonoidClass.coe_nsmul, sh, ap]; exact this.symm

end SteinbergRankThree.Bundles.Curves.Numbers
