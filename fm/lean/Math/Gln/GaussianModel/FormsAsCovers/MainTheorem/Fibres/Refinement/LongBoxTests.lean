import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.SliceKernels

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Language Filter Topology
open FormsAsCovers.Tests (Cox Sheaves RegularFrom)
open FormsAsCovers.Tests.Sheaves (thick_liesOn cost_cut_constant_pos)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso ext_ob_iff_isExt outIso isoClass_out)

def deep : Ultrafilter (ℕ × ℕ) := (hyperfilter ℕ).bind fun k => (hyperfilter ℕ).map (k, ·)

def depth (i : ℕ × ℕ) : ℝ := (i.2 + 1 : ℕ)

theorem one_le_depth (i) : 1 ≤ depth i := by simp [depth]
theorem depth_pos (i) : 0 < depth i := one_pos.trans_le (one_le_depth i)

theorem eventually_deep {p : ℕ × ℕ → Prop} (h : ∀ᶠ k in atTop, ∀ᶠ m in atTop, p (k, m)) : ∀ᶠ i in deep, p i :=
  Nat.hyperfilter_le_atTop (h.mono fun _ h => Nat.hyperfilter_le_atTop h)

theorem tendsto_deep {β : ℕ → ℝ} {b} (h : Tendsto β atTop (𝓝 b)) (c : ℕ → ℝ) : Tendsto (fun i => β i.1 + c i.1 / depth i) deep (𝓝 b) :=
  add_zero b ▸ Tendsto.add (fun _ m => eventually_deep ((h.eventually m).mono fun _ k => .of_forall fun _ => k)) fun _ m => eventually_deep <| .of_forall fun k =>
    ((tendsto_const_div_atTop_nhds_zero_nat (c k)).comp (tendsto_add_atTop_nat 1)).eventually m

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [NeZero r] [Algebra ℚ R] {P : Type} {K : Cox 𝔸 P} (reg : RegularFrom 𝔸 0) {z z' U : G}

local notation "𝕋" => K.sheaves reg R

theorem swaps {l : G} {Z W : P → ℝ} (pos : 0 ≤ K.ord l) (flat : l ∈ flats K W) (le : Z ≤ K.ord l) (on : ∀ M, (𝕋).LiesOn W M → NilpotentlyAnnihilates (K.form l) M → (𝕋).LiesOn Z M) :
    Swaps 𝕋 Z W where
  assoc := ext_assoc
  assoc' := ext_assoc'
  swap {X Y N} t x k := by
    obtain ⟨n, k⟩ := (liesOn_iff pos).1 (k.mono fun p _ => le p)
    obtain ⟨N', C, a, b, ext, dies⟩ := exists_swap t k
    rw [← twist_ord (K := K) (reg := reg)] at a ext
    obtain ⟨_, e, -, k⟩ := (𝕋).rotate ext
    exact ⟨N', _, C, a, b, ext, on _ (((thick_liesOn W).ext₃ e x ((thick_liesOn W).twist _ x)).imp fun _ => (k _).1) (.of_pow ⟨2, dies⟩), mass_flat (nsmul_mem flat n 𝕋 rfl) x⟩

variable {O : Over 𝒜} {A : Rich (O.axes 𝔸)} {V M : IsomorphismClass (O.axes 𝔸) R}

local notation "𝐅" => low (O.map 𝔸)

theorem liesOn_low {D} {reg' : RegularFrom (O.axes 𝔸) 0} (h : ((O.cox K).sheaves reg' R).LiesOn D M) : (𝕋).LiesOn D (𝐅 M) := h.imp fun _ => O.killed

theorem kills_low {n : ℕ} (p : 0 ≤ K.ord U) (k : Annihilates₂ ((O.cox K).form U ^ n) M) : (𝕋).Kills ((n : ℝ) • K.ord U) (𝐅 M) :=
  map_smul K.ord (n : ℝ) U ▸ O.killed ⟨(n : ℝ) • U, (smul_nonneg n.cast_nonneg p).trans (map_smul K.ord _ U).ge, le_sup_left, by rwa [(O.cox K).form_smul p]⟩

theorem mass_cone_low : (𝕋).mass ((𝕋).cone (K.ord U) (𝐅 M)) = (M.cone ((O.cox K).form U)).mass := by
  rw [← mass_low (O.map 𝔸), low_cone _ (O.sends K _)]; simp [Cox.sheaves]

namespace Fibre
variable (f : Fibre V z z' (O.cox K) A) {y y' e : ℕ → Form O.deg} {s s' : ℕ × ℕ → Multiset (IsomorphismClass 𝔸 R)} {a b b' c v v' : ℝ} {δ : IsomorphismClass 𝔸 R → ℝ}

abbrev special : P → ℝ := K.ord f.leg ⊓ K.ord f.leg'

theorem swaps : Swaps 𝕋 f.special f.wide := Finer.swaps reg f.nonneg.2 f.flat.2.2 inf_le_right fun M a b =>
  (a.mono fun p _ => f.mem.2 p).inf (isoClass_out M ▸ (K.liesOn_ord f.nonneg.2).2 (nil_iff.2 b)) ⟨K.mem_div.2 ⟨_, rfl⟩, f.nonneg.1⟩ ⟨K.mem_div.2 ⟨_, rfl⟩, f.nonneg.2⟩ (K.mem_div.2 f.div)

structure Seq (y : ℕ → Form O.deg) (b : ℝ) : Prop where
  meets (k : ℕ) : f.Meets (y k)
  slow : ∃ β, (∀ k, Slow z z' (y k).g (β k)) ∧ Tendsto β atTop (𝓝 b)

abbrev Rep (y : ℕ → Form O.deg) := Tends 𝕋 f.special f.wide deep depth fun i => 𝐅 (f.box (y i.1 ^ (i.2 + 1)))

def Grows (c : ℝ) : Prop := ∀ ⦃g b⦄, Slow z z' g b → (V.cone f.j).mass + ((V.cone f.j).twist (-g)).mass ≤ c * (b + 1)

def Leads (y y' : ℕ → Form O.deg) (b : ℝ) : Prop := ∃ β, Tendsto β atTop (𝓝 b) ∧ ∀ k, Slow z z' ((y' k).g - (y k).g) (β k) ∧ ∀ p : ℕ, ∃ u c, f.Meets u ∧ Slow z z' u.g c ∧
  ∀ n : ℕ, ∃ a ∈ O.deg (u.g + n • ((y' k).g - (y k).g)), ∃ b ∈ O.deg ((u * y' k ^ n).g - (f.j ^ p).g), (∀ x, Commute a (O.hom x) ∧ Commute b (O.hom x)) ∧ Commute a b ∧
    (u * y' k ^ n).x = a * (y k ^ n).x + b * (f.j ^ p).x

def Tail (y : ℕ → Form O.deg) (U : G) : Prop := ∃ e, f.Seq e 0 ∧ ∀ k, f.Divides (y k) ((O.cox K).form U * e k)

variable {f reg}

theorem ext_mul {y w : Form O.deg} (m : f.Meets y) (s : Slow z z' w.g b) : (𝐅 (f.box y)).Ext (𝐅 (f.box (y * w))) (𝐅 (f.box w)) :=
  low_ext _ (twist_eq m.box s ▸ cone_mul y w _)

theorem Seq.rep_mul (x : f.Seq y b) (x' : f.Seq y' b') : f.Rep reg y s → f.Rep reg y' s' → f.Rep reg (y * y') (s + s') :=
  .ext (.of_forall fun i => by rw [Pi.mul_apply, mul_pow]; exact ext_mul ((x.1 _).pow _) ((x'.2.choose_spec.1 _).pow _))

theorem Grows.near {y : Form O.deg} (g : f.Grows c) (m : f.Meets y) (s : Slow z z' y.g b) : Near 𝕋 f.special f.wide 0 (c * (b + 1)) (𝐅 (f.box y)) :=
  (near_bad (liesOn_low reg m.box)).mono ((mass_low _).trans_le (mass_cone.trans (g s)))

theorem Seq.rep_zero : f.Seq e 0 → f.Rep reg e 0 | ⟨m, β, s, t⟩ => let ⟨c, _, g⟩ := f.exists_mass
  ⟨_, mul_zero c ▸ (tendsto_deep t 1).const_mul c, .of_forall fun i => (Grows.near g ((m _).pow _) ((s _).pow _)).mono (by simp only [depth, Pi.one_apply]; field_simp; rfl)⟩

variable (reg) in
theorem Seq.exists_rep (nef : A.nef = K.nef) (x : f.Seq y b) (u : f.Holds U) : f.Tail y U →
    ∃ s, f.Rep reg y s ∧ ∀ δ, (𝕋).Slight f.special (K.ord f.leg') (K.ord f.leg) δ → HasMean (T := 𝕋) deep depth s δ 0 := by
  rintro ⟨e, ⟨me, ε, se, zero⟩, div⟩
  obtain ⟨my, β, sy, lim⟩ := x
  obtain ⟨b₀, top⟩ := lim.bddAbove_range
  obtain ⟨n, C, h⟩ := exists_local nef u b₀
  choose s t made good bad small gauge using fun i : ℕ × ℕ => h (sy i.1) (top ⟨_, rfl⟩) (se i.1) (my _) (me _) (div _) _ i.2.succ_pos
  have on (i N) (m : N ∈ s i) := liesOn_low reg (u.cross ((liesOn_iff f.nonneg.1).2 ⟨n, (good i N m).2⟩) (good i N m).1)
  refine ⟨fun i => (s i).map 𝐅, ⟨_, mul_zero C ▸ (tendsto_deep zero 1).const_mul C, .of_forall fun i => ⟨_, (made i).map 𝐅 fun _ _ _ => low_ext _,
    Multiset.forall_mem_map_iff.2 (on i), Multiset.forall_mem_map_iff.2 fun N m => liesOn_low reg (bad i N m), (tot_map ..).trans_le <|
      (tot_congr fun _ _ => mass_low _).trans_le ((small i).trans_eq (by simp only [depth, Pi.one_apply, Nat.succ_eq_add_one]; field_simp))⟩⟩, fun δ slight => ?_⟩
  obtain ⟨c, pos, le⟩ := slight n
  refine squeeze_zero_norm (fun i => ?_) (tendsto_deep tendsto_const_nhds fun _ => c * C)
  have := depth_pos i
  grw [zero_add, norm_div, Real.norm_of_nonneg this.le, Real.norm_eq_abs, tot_map, ← gauge i, ← abs_tot_le fun N m => 
    (le _ (on i N m) (kills_low reg f.nonneg.1 (good i N m).2)).trans_eq (congrArg _ (mass_cone_low reg))]

theorem near_lead {y w j : Form O.deg} {a b g s η} (e : g + w.g = y.g) (ma : a ∈ O.deg g) (mb : b ∈ O.deg (y.g - j.g)) (comm : ∀ x, Commute a (O.hom x) ∧ Commute b (O.hom x))
    (ab : Commute a b) (eq : y.x = a * w.x + b * j.x) (k : Annihilates₂ j M) (slow : Slow z z' w.g c) (on : (𝕋).LiesOn f.wide (𝐅 (M.cone y))) (on' : (𝕋).LiesOn f.wide (𝐅 (M.cone w)))
    (near : Near 𝕋 f.special f.wide s η (𝐅 (M.cone w))) : Near 𝕋 f.special f.wide s (η + (M.mass + (M.twist (-g)).mass)) (𝐅 (M.cone y)) := by
  obtain ⟨C, e₁, e₂⟩ := O.exists_cone e ma mb comm ab eq k
  rw [isoClass_out] at e₁ e₂
  obtain ⟨_, e, -, kills⟩ := (𝕋).rotate e₂
  replace on : (𝕋).LiesOn f.wide _ := ((thick_liesOn _).ext₃ e on on').imp fun _ => (kills _).1
  obtain ⟨-, p, deg⟩ := slow
  have same := f.steady 𝕋 rfl _ on p c
  rw [← deg] at same
  replace same := twist_ord.symm.trans same
  rw [IsomorphismClass.twist_twist, add_neg_cancel, twist_zero] at same
  rw [← same] at on e₂
  refine (zero_add s ▸ (near_bad on).ext e₂ near).mono ((add_comm ..).trans_le (add_le_add le_rfl ?_))
  obtain ⟨_, e, m, -⟩ := (𝕋).rotate e₁
  refine ((𝕋).mass_ext e).trans ?_
  rw [m, ← low_twist]; exact (congrArg₂ _ (mass_low _) (mass_low _)).le

variable (g : f.Grows c) (pos : 0 ≤ c) (test : (K.sheaves reg R).IsTest ((K.sheaves reg R).LiesOn f.special) a δ)
include g pos test

theorem Seq.exists_mean (x : f.Seq y b) (h : f.Rep reg y s) : ∃ v, HasMean (T := 𝕋) deep depth s δ v ∧ |v| ≤ a * (1 + 4 * (𝕋).cost 1) * (1 + c * (b + 1)) := by
  obtain ⟨m, β, slow, lim⟩ := x
  refine h.exists_mean (f.swaps reg) test depth_pos (((tendsto_deep lim 1).eventually_le_const (lt_add_one b)).mono fun i l =>
    ⟨liesOn_low reg ((m _).pow _).box, (mass_low _).trans_le (mass_cone.trans ((g ((slow _).pow _)).trans ?_))⟩)
  have := depth_pos i
  grw [← l]; simp only [depth, Pi.one_apply]; field_simp; rfl

theorem Leads.dist_le {d} (l : f.Leads y y' d) (x : f.Seq y b) (x' : f.Seq y' b') (h : f.Rep reg y s) (h' : f.Rep reg y' s')
    (k : HasMean (T := 𝕋) deep depth s δ v) (k' : HasMean (T := 𝕋) deep depth s' δ v') : |v - v'| ≤ a * (1 + 4 * (𝕋).cost 1) * (c * d) := by
  obtain ⟨β, lim, l⟩ := l
  choose slow l using l
  choose u γ meets su l using fun k => l k 2
  have small : Tends 𝕋 f.special f.wide deep depth (fun i => 𝐅 (f.box (u i.1))) 0 := ⟨_, tendsto_deep tendsto_const_nhds fun k => c * (γ k + 1),
    .of_forall fun i => by simpa [(depth_pos i).ne'] using g.near (meets i.1) (su _)⟩
  replace h' := zero_add s' ▸ small.ext (.of_forall fun i : ℕ × ℕ => ext_mul (meets i.1) ((x'.2.choose_spec.1 i.1).pow (i.2 + 1))) h'
  refine h.dist_le (f.swaps reg) test depth_pos h' k k' ((tendsto_deep lim (γ · + 1)).const_mul c) (.of_forall fun i s η near => ?_)
  obtain ⟨a, ma, b, mb, comm, ab, eq⟩ := l i.1 (i.2 + 1)
  have q : Slow z z' ((i.2 + 1) • ((y' i.1).g - (y i.1).g)) _ := Slow.pow (y := (O.cox K).form _) _ (slow i.1)
  exact (near_lead (by simp only [mul_g, pow_g]; module) ma mb comm ab eq (sq_annihilates_cone f.j V) ((x.2.choose_spec.1 i.1).pow _)
    ((thick_liesOn _).ext₂ (ext_mul (meets i.1) ((x'.2.choose_spec.1 i.1).pow _)) (liesOn_low reg (meets _).box) (liesOn_low reg ((x'.1 _).pow _).box))
    (liesOn_low reg ((x.1 _).pow _).box) near).mono (add_le_add le_rfl ((g ((su i.1).add q)).trans_eq (by simp only [depth]; field_simp; ring)))

end Fibre
end FormsAsCovers.Summit.Fibres.Finer
