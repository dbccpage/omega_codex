import Gln.GaussianModel.RankTwo.Leaf.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {𝓛 : Leaf 𝒜}

namespace Tube

theorem on_oper (P : Polys τ F) {T} (h : IsOper Adm T) : (On P.sites).HasMap (P.oper ι κ T) :=
  P.hasMap_op _ _ fun _ _ => P.on (h.block.part ..)

theorem on_kernel (P : Polys τ F) (v c ε) : On P.sites (P.kernel ι v c ε) :=
  Class.inf _ ((on_oper P (.jet (.adm 0) _)).image (Class.top _)) ((on_oper P (.jet (.adm c) _)).preimage (Class.bot _))

theorem on_zeros (𝒜 : Line τ F) (v α ε) : On 𝒜.sites (𝒜.zeros v α ε) := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  rw [← e.on_iff, h.zeros, ← h.sites]; exact on_kernel ..

theorem jets_sup {b b' A B} {J J' : Jet F ι} (h : 𝓛.Jets b A J) (h' : 𝓛.Jets b' B J') :
    𝓛.Jets (b + b') (fun z => A z ⊔ B z) fun m θ => J m θ ⊔ J' m θ := by
  have := 𝓛.jets_map (.fst + .snd) (𝓛.jets_inf (𝓛.jets_comap .fst h) (𝓛.jets_comap .snd h'))
  convert this using 1
  · funext z; exact Lin.Sub.sup_eq_map ..
  funext m θ; ext x
  simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap]
  constructor
  · rintro ⟨y, a, z, b, rfl⟩
    exact ⟨fun p => p.2.elim (y ⟨p.1, ·⟩) (z ⟨p.1, ·⟩), ⟨by convert a; ext; simp, by convert b; ext; simp⟩, by ext; simp⟩
  · rintro ⟨y, ⟨a, b⟩, rfl⟩
    exact ⟨_, a, _, b, by ext; simp⟩

theorem rank_eq {A : Pt → F.Sub ι} {r} (h : Tendsto (fun z => rk (A z)) generic (𝓝 r)) : rank A = r := h.limUnder_eq

theorem rk_zeros (𝒜 : Line τ F) {v : ℕ} (α) {ε : ℝ} (h : ε ∈ Set.Icc (0 : ℝ) v) : rk (𝒜.zeros v α ε) = v - ε := by
  obtain ⟨_, _, _, _, e, P, m⟩ := 𝒜.model
  have := P.rk_kernel (κ := Fin v) (.adm α) h.1 h.2 (by simp)
  rw [← m.zeros] at this; simpa using this

end Tube

namespace Marked
open Tube
variable (X Y : Marked 𝓛)

theorem tendsto_rk (g) : Tendsto (fun z => rk (X.fn g z)) generic (𝓝 (1 - X.r g)) := by
  simpa [← X.corank_fn, corank] using 𝓛.tendsto_rank (𝓛.jets_size (X.isJets g))

theorem r_mem (g) : X.r g ∈ Set.Icc 0 1 :=
  ⟨sub_le_self_iff _ |>.1 (le_of_tendsto' (X.tendsto_rk g) fun _ => rk_le_one _), sub_nonneg.1 (ge_of_tendsto' (X.tendsto_rk g) fun _ => rk_nonneg _)⟩

@[simp] theorem r_lower (g) (φ : Adele) : X.r (g * slide φ) = X.r g := by
  have := X.free (g * slide φ) 1 0 1 (by simp)
  rw [X.jets_lower, X.free g 1 _ 1 (by simp)] at this; simpa using this.symm

@[fun_prop] theorem continuous_r : Continuous X.r := by
  have := X.continuous_jets 1
  exact Continuous.congr (f := fun g => 𝒜.jetRank (X.jets g 1 0) 1) (by unfold Line.jetRank; fun_prop) fun g => by simp [X.free g 1 0 1]

variable (𝓛) in
@[simps] def one : Marked 𝓛 where
  fn _ _ := ⊥
  jets _ _ _ := ⊥
  r _ := 1
  size := 0
  sites := ∅
  countable := by simp
  disjoint := by simp
  on_fn _ _ := Class.bot _
  on_jets _ _ _ := Class.bot _
  isJets _ := by
    convert 𝓛.jets_const (Class.bot _ (ι := Unit))
    ext; simp [funext_iff]
  fn_lower _ _ _ := rfl
  jets_lower _ _ _ _ := rfl
  corank_fn _ := by rw [corank, rank_eq tendsto_const_nhds]; simp
  free _ m _ a h := by simp [Line.jetRank, exc, rk_zeros 𝒜 0 h]
  exc_sup := by simp
  continuous_fn _ _ e := by simp [e.le]
  continuous_jets _ := continuous_const

@[simps] def copy (σ : Equiv.Perm Site) (h : ∀ s ∈ 𝒜.sites, σ s = s) : Marked 𝓛 where
  fn g z := perm σ (X.fn g z)
  jets g m θ := perm σ (X.jets g m θ)
  r := X.r
  size := X.size
  sites := σ '' X.sites
  countable := X.countable.image _
  disjoint := Site.image_of_fix h ▸ (Set.disjoint_image_iff σ.injective).2 X.disjoint
  on_fn g z := On.image (X.on_fn g z) σ
  on_jets g m θ := On.copy (X.on_jets g m θ) h
  isJets g := 𝓛.jets_perm h (X.isJets g)
  fn_lower := by simp [X.fn_lower]
  jets_lower := by simp [X.jets_lower]
  corank_fn g := by simp [← X.corank_fn, corank, rank]
  free g m θ a l := by
    have : perm σ ((𝒜.zeros m 0 a).left Unit) = _ := On.fixed (Class.left _ (on_zeros 𝒜 m 0 a)) h
    rw [← X.free g m θ a l, Line.jetRank, Line.jetRank]
    conv_lhs => rw [← this, ← Hom.map_sup]
    simp [exc, -Hom.map_sup]
  exc_sup g m θ Z o := by
    have e (Z : F.Sub (Fin m × Unit)) : exc ⊤ (perm σ Z) = exc ⊤ Z := by simp [exc]
    have := X.exc_sup g m θ (X := perm σ⁻¹ Z) (by simpa [← Set.image_compl_eq σ.bijective] using On.image o σ⁻¹)
    rw [← e, ← e (perm _ Z)] at this; simpa using this
  continuous_fn := by simpa using X.continuous_fn
  continuous_jets m := by have := X.continuous_jets m; fun_prop

theorem corank_sup (d : Disjoint X.sites Y.sites) (g) : corank (fun z => X.fn g z ⊔ Y.fn g z) = X.r g * Y.r g := by
  rw [corank, rank_eq ((((X.tendsto_rk g).const_sub 1).mul ((Y.tendsto_rk g).const_sub 1)).const_sub 1 |>.congr fun z =>
    (On.indep (X.on_fn g z) (Y.on_fn g z) d).rk_sup.symm)]
  ring

theorem corank_jets_sup_jets_sup_le (d : Disjoint X.sites Y.sites) (g m θ) {Z} (o : On (X.sites ∪ Y.sites)ᶜ Z) :
    exc ⊤ (X.jets g m θ ⊔ Y.jets g m θ ⊔ Z) ≤ X.r g * exc ⊤ (Y.jets g m θ ⊔ Z) := by
  rw [sup_assoc]; exact X.exc_sup g m θ (by sites [Y.on_jets g m θ, X.disjoint])

@[simps] def mul (d : Disjoint X.sites Y.sites) : Marked 𝓛 where
  fn g z := X.fn g z ⊔ Y.fn g z
  jets g m θ := X.jets g m θ ⊔ Y.jets g m θ
  r g := X.r g * Y.r g
  size := X.size + Y.size
  sites := X.sites ∪ Y.sites
  countable := X.countable.union Y.countable
  disjoint := X.disjoint.union_right Y.disjoint
  on_fn g z := Class.sup _ (On.inl (X.on_fn g z)) (On.inr (Y.on_fn g z))
  on_jets g m θ := by sites [X.on_jets g m θ, Y.on_jets g m θ]
  isJets g := jets_sup (X.isJets g) (Y.isJets g)
  fn_lower := by simp [X.fn_lower, Y.fn_lower]
  jets_lower := by simp [X.jets_lower, Y.jets_lower]
  corank_fn := X.corank_sup Y d
  free g := 𝓛.jets_mul (X.isJets g) (Y.isJets g) (X.free g) (Y.free g) (X.corank_sup Y d g) fun m θ a l =>
    (X.corank_jets_sup_jets_sup_le Y d g m θ (by sites [on_zeros 𝒜 m 0 a, X.disjoint, Y.disjoint])).trans_eq (by rw [← Line.jetRank, Y.free g m θ a l]; ring)
  exc_sup g m θ Z o := by
    have := (X.r_mem g).1
    grw [X.corank_jets_sup_jets_sup_le Y d g m θ o, Y.exc_sup g m θ (by sites), mul_assoc]
  continuous_fn g η e := by
    filter_upwards [X.continuous_fn g _ (half_pos e), Y.continuous_fn g _ (half_pos e)] with g' a b
    filter_upwards [a, b] with z a b
    exact (dist_sup_sup ..).trans (by linarith)
  continuous_jets m := (X.continuous_jets m).sup (Y.continuous_jets m)

theorem exists_fresh {S : Set Site} (c : S.Countable) : ∃ σ : Equiv.Perm Site, (∀ s ∈ 𝒜.sites, σ s = s) ∧ Disjoint S (σ '' X.sites) :=
  exists_copy 𝒜.countable X.countable c X.disjoint

def fresh {S : Set Site} (c : S.Countable) : Marked 𝓛 := X.copy _ (X.exists_fresh c).choose_spec.1

theorem disjoint_fresh {S : Set Site} (c : S.Countable) : Disjoint S (X.fresh c).sites := (X.exists_fresh c).choose_spec.2

@[simp] theorem fresh_r {S : Set Site} (c : S.Countable) : (X.fresh c).r = X.r := rfl

abbrev times : Marked 𝓛 := X.mul (Y.fresh X.countable) (Y.disjoint_fresh _)

def pow : ℕ → Marked 𝓛
  | 0 => .one 𝓛
  | k + 1 => X.times (pow k)

@[simp] theorem pow_r (k g) : (X.pow k).r g = X.r g ^ k := by induction k <;> simp [pow, pow_succ', *]

end Marked
end RankTwoForms.Leaf
