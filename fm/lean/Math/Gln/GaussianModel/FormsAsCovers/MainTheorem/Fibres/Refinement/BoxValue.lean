import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.TwoFibres

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.Fibre
open RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Language Filter Topology
open FormsAsCovers.Tests (Cox Sheaves RegularFrom)
open FormsAsCovers.Tests.Sheaves (thick_liesOn cost_cut_constant_pos)
open FormsAsCovers.Tests.Cox (IsomorphismClass)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] [NeZero r] [Algebra ℚ R] {P : Type} {K : Cox 𝔸 P} {reg : RegularFrom 𝔸 0} {z z' : G}
  {O : Over 𝒜} {A : Rich (O.axes 𝔸)} {V : IsomorphismClass (O.axes 𝔸) R} {f : Fibre V z z' (O.cox K) A} {a b c η η' t t' : ℝ} {δ : IsomorphismClass 𝔸 R → ℝ} {p m : ℕ} {y w : Form O.deg}

local notation "𝕋" => K.sheaves reg R
local notation "𝐅" => low (O.map 𝔸)
local notation "𝕊" => Cox.sheaves (O.cox K) A.regular R

theorem Meets.long (k : f.Meets y) (p : ℕ) : (𝕊).LiesOn f.wide ((V.cone (f.j ^ p)).cone y) :=
  k (f.fades _ · · |>.cone y) ((fades_cone ..).of_pow.cone y) (fades_cone ..)

variable (reg f δ p) in
structure Val (y : Form O.deg) (t η : ℝ) : Prop where
  lies : (𝕊).LiesOn f.wide ((V.cone (f.j ^ p)).cone y)
  slow : ∃ b, Slow z z' y.g b
  near : ∃ s, tot s δ = t ∧ Near 𝕋 f.special f.wide s η (𝐅 ((V.cone (f.j ^ p)).cone y))

theorem Val.mul : Val reg f δ p y t η → Val reg f δ p w t' η' → Val reg f δ p (y * w) (t + t') (η + η') := by
  rintro ⟨a, ⟨_, x⟩, _, rfl, h⟩ ⟨b, ⟨_, x'⟩, _, rfl, h'⟩
  have e := twist_eq a x' ▸ cone_mul y w (V.cone (f.j ^ p))
  exact ⟨(thick_liesOn _).ext₂ e a b, ⟨_, x.add x'⟩, _, tot_add, h.ext (low_ext _ e) h'⟩

theorem Val.pow (h : Val reg f δ p y t η) (pos : 0 < m) : Val reg f δ p (y ^ m) (m * t) (m * η) := by
  induction m, pos using Nat.le_induction with
  | base => simpa
  | succ m _ ih => simpa only [pow_succ, Nat.cast_succ, add_one_mul] using ih.mul h

theorem Seq.abs_le {y s v} (x : f.Seq y b) (p0 : 0 < p) (g : ∀ ⦃g b⦄, Slow z z' g b → (V.cone (f.j ^ p)).mass + ((V.cone (f.j ^ p)).twist (-g)).mass ≤ c * (b + 1))
    (test : (𝕋).IsTest ((𝕋).LiesOn f.special) a δ) (rep : f.Rep reg y s) (mean : HasMean (T := 𝕋) deep depth s δ v) : |p * v| ≤ a * (1 + 4 * (𝕋).cost 1) * (c * b) := by
  obtain ⟨⟨m, β, slow, lim⟩, ξ, tiny, rep⟩ := And.intro x rep
  refine (le_of_tendsto_of_tendsto (Tendsto.const_mul (p : ℝ) mean).abs (((tiny.const_mul (p : ℝ)).add ((tendsto_deep lim 1).const_mul c)).const_mul
    (a * (1 + 4 * (𝕋).cost 1))) (rep.mono fun i h => ?_)).trans_eq (by ring)
  have := (cone_comm _ (f.j ^ p) V ▸ near_pow ((m _).pow _) h p0 :).unique (f.swaps reg) test
    ((near_bad (liesOn_low reg (((m _).pow _).long p))).mono ((mass_low _).trans_le (mass_cone.trans (g ((slow i.1).pow (i.2 + 1))))))
  have pos := depth_pos i
  rw [tot_nsmul, show tot 0 _ = 0 from rfl, sub_zero] at this
  simp only [← mul_div_assoc, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  exact this.trans_eq (by simp only [depth, Pi.one_apply]; field_simp)

theorem Leads.value {y e : ℕ → Form O.deg} {γ b' s σ v} (l : f.Leads (y * y) (y * ((fun _ => w) * e)) γ) (x : f.Seq y b) (zero : f.Seq e 0) (meets : f.Meets w)
    (slow : Slow z z' w.g b') (p0 : 0 < p) (m0 : 0 < m) (g : ∀ ⦃g b⦄, Slow z z' g b → (V.cone (f.j ^ p)).mass + ((V.cone (f.j ^ p)).twist (-g)).mass ≤ c * (b + 1))
    (test : (𝕋).IsTest ((𝕋).LiesOn f.special) a δ) (rep : f.Rep reg y s) (mean : HasMean (T := 𝕋) deep depth s δ v)
    (near : Near 𝕋 f.special f.wide σ η (𝐅 ((V.cone (f.j ^ p)).cone (w ^ m)))) : |m * p * v - tot σ δ| ≤ a * (1 + 4 * (𝕋).cost 1) * (η + c * m * γ) := by
  obtain ⟨⟨β, lim, l⟩, ⟨me, ε, se, small⟩, ξ, tiny, rep⟩ := And.intro l (And.intro zero rep)
  choose u κ mu su k using fun k => (l k).2 (p * 2)
  have null {y : Form O.deg} {b} (k : f.Meets y) (s : Slow z z' y.g b) : Val reg f δ p y 0 (c * (b + 1)) :=
    ⟨k.long p, ⟨_, s⟩, 0, rfl, (near_bad (liesOn_low reg (k.long p))).mono ((mass_low _).trans_le (mass_cone.trans (g s)))⟩
  refine (le_of_tendsto_of_tendsto ((Tendsto.const_mul (m * p : ℝ) mean).sub_const (tot σ δ)).abs (((tiny.const_mul (3 * m * p : ℝ)).add
    (tendsto_deep (((lim.add small).const_mul (c * m)).const_add η) fun k => c * (2 * κ k + 3))).const_mul (a * (1 + 4 * (𝕋).cost 1))) ?_).trans_eq (by ring)
  filter_upwards [rep] with ⟨i, n⟩ h
  have sy := x.2.choose_spec.1 i
  have one := Val.pow (δ := δ) ⟨((x.1 i).pow _).long p, ⟨_, sy.pow _⟩, _, rfl, cone_comm _ (f.j ^ p) V ▸ near_pow ((x.1 i).pow (n + 1)) h p0⟩ m0
  have two := Val.pow (δ := δ) ⟨(meets.pow m).long p, ⟨_, slow.pow m⟩, _, rfl, near⟩ (m := n + 1) n.succ_pos
  rw [← pow_mul] at one; rw [← pow_mul'] at two
  replace two := (null (mu i) (su i)).mul (one.mul (two.mul (null ((me i).pow ((n + 1) * m)) ((se i).pow _))))
  replace one := one.mul one
  simp only [← mul_pow] at one two
  obtain ⟨⟨on, ⟨_, deg⟩, _, e₁, h₁⟩, on', -, _, e₂, h₂⟩ := And.intro one two
  obtain ⟨_, ma, _, mb, comm, ab, eq⟩ := k i ((n + 1) * m)
  have q : Slow z z' (((n + 1) * m) • _) _ := Slow.pow (y := (O.cox K).form _) _ (l i).1
  have := ((near_lead (by simp only [mul_g, pow_g]; module) ma mb comm ab eq (pow_mul f.j p 2 ▸ sq_annihilates_cone _ V) deg (liesOn_low reg on') (liesOn_low reg on) h₁).mono
    (add_le_add le_rfl (g ((su i).add q)))).unique (f.swaps reg) test h₂
  have pos := depth_pos (i, n)
  erw [e₁, e₂] at this
  rw [← mul_le_mul_iff_left₀ pos]
  convert this using 1
  · nth_rw 2 [← abs_of_pos pos]; rw [← abs_mul]; congr 1; simp only [depth, tot_nsmul]; field_simp; ring!
  simp only [depth]; push_cast; field_simp; ring

end FormsAsCovers.Summit.Fibres.Finer.Fibre
