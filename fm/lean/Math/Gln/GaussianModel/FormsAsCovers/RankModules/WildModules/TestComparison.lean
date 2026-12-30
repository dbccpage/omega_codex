import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.GradingRelation
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.ChainPullback
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Regularity

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open FormsAsCovers.Tuples.Stable (box mem_box exc_img_eq_exc_pre exc_img_img_le)
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {ι : Type} {M : Kron k ι} {j : SitedFieldEmbedding k N} {R : Set Site}
  {b t : N.Sub Unit → N.Sub Unit → ℝ} {n : ℕ} {a d : Op k} {γ η η' α : ℝ} {g : Laurent.Sym}

theorem Kron.IsPiece.moved {X Z Z' : N.Sub Unit} (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) :
    M.IsPiece X Z Z' → M.IsPiece (perm g X) (perm g Z) (perm g Z') := fun ⟨l, S, s, x, z, z'⟩ =>
  ⟨by simpa, g '' S, Site.image_of_fix f ▸ Set.image_mono s, On.image x g, g.image_compl S ▸ On.image z g, g.image_compl S ▸ On.image z' g⟩

theorem Kron.HasStableTests.moved (h : M.HasStableTests j d t γ η α) (l : Lies (M.sites ∪ M.spare) d) (f : ∀ s ∈ M.sites ∪ M.spare, g s = s) :
    M.HasStableTests j d (fun A B => t (perm g A) (perm g B)) γ η α := by
  have e {a : Op k} (l : Lies (M.sites ∪ M.spare) a) : (a.map j.toHom).map (perm g).toHom = a.map j.toHom := (smul_map j g a).trans (by rw [l.fixed f])
  have r := e l ▸ irregularity_map (perm g) (d.map j.toHom)
  refine ⟨fun w p => by simpa using h.bound (w.moved f) (p.moved f), fun x y z u v => h.add (x.moved f) (y.moved f) (z.moved f) (by simpa) (by simpa),
    fun p m m' w w' s s' i i' rel => ?_⟩
  exact h.robust p (fun _ _ l => (perm g).mono (m l)) (fun _ _ l => (perm g).mono (m' l)) (w · |>.moved f) (w' · |>.moved f) (by simpa using s) (by simpa using s')
    (by simpa only [r]) (by simpa only [r]) (by simpa only [e (M.letter_lies _)] using rel.map (perm g))

namespace Degeneration
variable (Δ : Degeneration j R b)

theorem graph_lim (a : Op k) : ((up Δ.emb a).map Δ.e.toHom).graph = Δ.Λ.lim fun i => (a.map (Δ.ground i).toHom).graph := by simp [Δ.e_emb]

variable (M n) in
structure Side where
  P : N.Sub Unit
  wild : M.IsWild j P
  far : On Δ.sitesᶜ P
  D : ℕ → N.Sub Unit
  mono : Monotone D
  zero : D 0 = ⊥
  last : D n = ⊤
  wild_step (l) : M.IsWild j (D l)
  far_step (l) : On Δ.sitesᶜ (D l)
  Z : Δ.L.Sub Unit
  V (i) : (Δ.Q i).lin.Sub Unit
  value (i) : On (M.sites ∪ M.spare)ᶜ ((Δ.Q i).raise (V i))
  lim : Δ.Λ.lim V = Δ.e Z

namespace Side
variable {Δ} (s : Δ.Side M n)

def step (l : ℕ) : Δ.L.Sub Unit := Δ.φ s.P ⊓ s.Z ⊓ Δ.φ (s.D l)

def term (i) (l : ℕ) : (Δ.Q i).lin.Sub Unit := (Δ.Q i).lax s.P ⊓ s.V i ⊓ (Δ.Q i).lax (s.D l)

theorem e_step (l) : Δ.e (s.step l) = Δ.Λ.lim (s.term · l) := by simp [step, term, Δ.e_φ s.far, Δ.e_φ (s.far_step l), s.lim]

theorem term_mono (i) : Monotone (s.term i) := fun _ _ l => inf_le_inf_left _ (Lax.mono _ (s.mono l))

theorem term_le (i l) : s.term i l ≤ (Δ.Q i).lax s.P := inf_le_left.trans inf_le_left

theorem pull_eq (i l) : s.P ⊓ (Δ.Q i).raise (s.term i l) = s.P ⊓ (Δ.Q i).raise (s.V i ⊓ (Δ.Q i).lax (s.D l)) :=
  eq_of_le_of_rk_le (inf_le_inf_left _ ((Δ.Q i).raise_le_iff.2 (inf_le_inf_right _ inf_le_right))) (by
    simp only [Piece.rk_pull, term, inf_assoc, inf_left_idem, le_refl])

end Side

variable (acts : Acts j) (sub : M.sites ∪ M.spare ⊆ R)
include acts sub

theorem induces (l : Lies (M.sites ∪ M.spare) a) (i) : Piece.Induces (Δ.Q i) (a.map j.toHom) (a.map (Δ.ground i).toHom) :=
  have l := l.mono (sub.trans Δ.disjoint.subset_compl_right)
  ⟨acts.keeps (Δ.on_top i) l, by simpa using Δ.ground_eq i (Op.lies_iff.1 l)⟩

theorem tendsto_growth {P V Z} (w : M.IsWild j P) (o : On Δ.sitesᶜ P) (lim : Δ.Λ.lim V = Δ.e Z) :
    Tendsto (fun i => (M.growth j (P ⊓ (Δ.Q i).raise (V i)) - M.growth j (P ⊓ (Δ.Q i).bot)) / (Δ.Q i).size) Δ.𝒰 (𝓝 (M.tilt Δ.emb (Δ.φ P ⊓ Z))) := by
  have t (a : Op k) : Tendsto (fun i => rk (img (a.map (Δ.ground i).toHom) ((Δ.Q i).lax P ⊓ V i))) Δ.𝒰 (𝓝 (rk (img (up Δ.emb a) (Δ.φ P ⊓ Z)))) := by
    convert Δ.Λ.tendsto_rk _ using 2
    rw [← img_ultra Δ.Λ (Δ.graph_lim a), ← Δ.e.rk_eq, ← img_map]; simp [lim, Δ.e_φ o]
  have e {a} (m : a ∈ own M.toMod) i (idem : a * a = a) :=
    have l : Lies (M.sites ∪ M.spare) a := Lies.mono m.2 Set.subset_union_left
    (Δ.induces acts sub l i).rk_img (w.keeps m.1 l) (acts.keeps (Δ.on_bot i) (l.mono (sub.trans Δ.disjoint.subset_compl_right)))
      (IsIdempotentElem.map idem (Op.mapHom j.toHom))
  refine ((t M.q).sub ((t M.p).const_mul M.l)).congr fun i => ?_
  rw [eq_div_iff (Δ.Q i).size_pos.ne', Kron.growth, Kron.growth, e M.p_mem i M.p_idem, e M.q_mem i M.q_idem]; ring

variable {Δ}

theorem Side.wild_pull (s : Δ.Side M n) (i l) : M.IsWild j (s.P ⊓ (Δ.Q i).raise (s.term i l)) := by
  have w {Z} (o : On Δ.sites Z) : M.IsWild j Z := .value acts (On.compl o (Δ.disjoint.mono_left sub))
  rw [s.pull_eq]
  simpa [Subquot.raise_lax] using s.wild.inf (.inf (.value acts (s.value i)) (((s.wild_step l).inf (w (Δ.on_top i))).sup (w (Δ.on_bot i))))

theorem Side.eventually_le [Finite ι] (s s' : Δ.Side M n) (h : M.HasStableTests j d t γ η α) (m : d ∈ M.ring) (l : Lies (M.sites ∪ M.spare) d)
    (pos : 0 < rk s.Z) (ep : 0 ≤ η) (lt : η' < η * rk s.Z) {Θ} (rel : Relates (n := n) (fun x => up Δ.emb (M.letter x)) η' s.step s'.step Θ)
    (reg : ∑ l ∈ .range n, irregularity (up Δ.emb d) (s.step l) (s.step (l + 1)) ≤ η')
    (reg' : ∑ l ∈ .range n, irregularity (up Δ.emb d) (s'.step l) (s'.step (l + 1)) ≤ η') :
    ∀ᶠ i in Δ.𝒰, ∀ g : Laurent.Sym, (∀ s ∈ M.sites ∪ M.spare, g s = s) → t (perm g (s'.P ⊓ (Δ.Q i).bot)) (perm g (s'.P ⊓ (Δ.Q i).raise (s'.V i))) ≤
      t (perm g (s.P ⊓ (Δ.Q i).bot)) (perm g (s.P ⊓ (Δ.Q i).raise (s.V i))) + α * ((Δ.Q i).size * max (rk (s.V i)) (rk (s'.V i))) := by
  obtain ⟨c, lo, hi⟩ := exists_between lt
  have z := Δ.Λ.tendsto_rk s.V
  rw [s.lim, Emb.rk_eq] at z
  have late (s : Δ.Side M n) (reg : ∑ l ∈ .range n, irregularity (up Δ.emb d) (s.step l) (s.step (l + 1)) ≤ η') :=
    (tendsto_finsetSum (.range n) fun l _ => tendsto_irregularity Δ.Λ (Δ.graph_lim d) (s.term · l) (s.term · (l + 1))).eventually_le_const (u := c)
      (by simpa only [← s.e_step, irregularity_map] using reg.trans_lt lo)
  replace rel := rel.map Δ.e
  simp only [Side.e_step] at rel
  filter_upwards [z.eventually_const_lt pos, (z.const_mul η).eventually_const_le hi, late s reg, late s' reg',
    rel.eventually Δ.Λ (fun _ => Δ.graph_lim _) s.term_mono s'.term_mono lo] with i pos hi reg reg' ⟨_, rel⟩ g f
  have p := (Δ.Q i).size_pos
  have small : (Δ.Q i).size * c ≤ η * ((Δ.Q i).size * max (rk (s.V i)) (rk (s'.V i))) := by grw [hi, ← le_max_left, mul_left_comm]
  have size (s : Δ.Side M n) {r} (l : rk (s.V i) ≤ r) :
      rk (s.P ⊓ (Δ.Q i).raise (s.term i n)) - rk (s.P ⊓ (Δ.Q i).raise (s.term i 0)) ≤ (Δ.Q i).size * r := by
    simp only [s.pull_eq, Piece.rk_pull]; simpa [s.zero, s.last, p] using (rk_mono inf_le_right).trans l
  have irr (s : Δ.Side M n) x y := (Δ.induces acts sub l i).irregularity (s.wild.keeps m l) (s.term_le i x) (s.term_le i y)
  have mono (s : Δ.Side M n) : Monotone fun l => s.P ⊓ (Δ.Q i).raise (s.term i l) := fun _ _ l => inf_le_inf_left _ ((Δ.Q i).raise_le_iff.2 (s.term_mono i l))
  have := (h.moved l f).robust (by positivity) (mono s) (mono s') (s.wild_pull acts sub i) (s'.wild_pull acts sub i) (size s (le_max_left ..))
    (size s' (le_max_right ..)) (by simp only [irr]; grw [← Finset.mul_sum, reg, small]) (by simp only [irr]; grw [← Finset.mul_sum, reg', small])
    (Piece.relates rel (fun x => Δ.induces acts sub (M.letter_lies x) i) (fun x => s.wild.keeps (M.letter_mem x) (M.letter_lies x))
      (fun x => s'.wild.keeps (M.letter_mem x) (M.letter_lies x)) (s.term_le i) (s'.term_le i) small)
  simp only [Side.pull_eq] at this
  simpa [Side.zero, Side.last] using this

end Degeneration
end FormsAsCovers.Labels
