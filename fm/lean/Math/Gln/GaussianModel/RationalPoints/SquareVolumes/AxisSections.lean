import Gln.GaussianModel.RationalPoints.SquareVolumes.SharpPointHypotheses
import Gln.GaussianModel.RationalPoints.SquareVolumes.DeterminantalPolynomial
import Gln.GaussianModel.RationalPoints.SquareVolumes.QuadraticForm
import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.Defs

noncomputable section
namespace GaussianFoundations.Points.Square
open Lin.Sub Filter Herm Point Rules Sum
variable {k : Type} [Field k] [Ground k] {I ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L L' : Lin} [World L] [World L'] [Sheaves L]
  [Places L] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L'] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] {Λ : Flat c L'}
  [Λ.emb.KeepsScalars k] {E : (σ → M k) → Submodule k (ι → k)} {P : σ → Point k L'} {Q : τ → Point k L'} {ψ : Z → ℝ} {l : Filter I} {w : ℝ}

theorem Sharps.exists_scalarMap_eq_sections (h : Sharps Λ P) (p : Profile ψ) (f : Matrix κ ι k) {E'} (b : Subbundle E) (b' : Subbundle E')
    (e : ∀ p, (E p).map (actₗ k f) = E' p) : ∃ w, ∀ F : Axis c, w ≤ F.width → (∀ j, On F.sitesᶜ (P j line)) →
      (Λ.Γ F (Point.pi P E) ⊓ (Λ.emb (F.K ψ)).pow ι).scalarMap₂ f = Λ.Γ F (Point.pi P E') ⊓ (Λ.emb (F.K ψ)).pow κ := by
  have key {ι : Type} [Finite ι] {E : (σ → M k) → Submodule k (ι → k)} (b : Subbundle E) :
      ∀ᶠ w in atTop, h0 ⊥ (Point.pi P E) (w - mass ψ) = (w - mass ψ) * rk (Point.pi P E) - ht (Point.pi P E) :=
    let ⟨a, s⟩ := h.slopes E
    (eventually_ge_atTop (mass ψ - a)).mono fun w l => by rw [s.h0_eq ⟨Bdl.bot, h.bundle_pi E, bot_le⟩ (by linarith)]; simp; ring
  refine (eventually_atTop.1 ((key b).and ((key b').and (key (b.ker b' f e))))).imp fun w q F l o => ?_
  obtain ⟨x, y, z⟩ := q _ l
  rw [← rk_Γ_K (h.off o _) p] at x y z
  rw [(Point.pi P).ker_eq f b (b.ker b' f e) (by simp)] at z
  simp only [Λ.Γ_inf, Λ.Sections_scalarComap, Lax.map_bot] at z
  have u := rk_kexact f (Λ.Γ F (Point.pi P E) ⊓ (Λ.emb (F.K ψ)).pow ι)
  have v := rk_kexact f (Point.pi P E)
  have i := (Point.pi P).image f b b' e
  rw [inf_right_comm] at u
  rw [← i] at v
  refine eq_of_le_of_rk_le (le_inf ((scalarMap₂_mono f inf_le_left).trans (i ▸ Lax.scalarMap_map_le ..)) (scalarMap_le_iff_le_scalarComap.2 (inf_le_right.trans (pow_le_scalarComap ..))))
    (le_of_mul_le_mul_left (le_of_eq ?_) F.width_pos)
  linear_combination y + z - x - F.width * u + (F.width - mass ψ) * v + h.ht_exact f b b' e

variable (Λ P) in
def secs (F : I → Axis c) (j : σ) (i : I) : L'.Sub (Fin 4) := Λ.Γ (F i) (P j line)

variable (l P) in
structure Wide (F : I → Axis c) : Prop where
  tendsto : Tendsto (fun i => (F i).width) l atTop
  on (i j) : On (F i).sitesᶜ (P j line)

omit [Ground k] [Fintype σ] in
theorem Wide.comp {F : I → Axis c} (a : Wide P l F) {J : Type} {l' : Filter J} {e} (t : Tendsto e l' l) : Wide P l' (F ∘ e) := ⟨a.tendsto.comp t, fun _ => a.on _⟩

variable (l) in
def widths (F : I → Axis c) : Germ l ℝ := ↑fun i => (F i).width

section
variable {F : I → Axis c} (h : Sharps Λ P) (o : Wide P l F)
include h o

theorem Sharps.lined' : Lined k l (secs Λ P F) ∧ ∀ {ι : Type} [Finite ι] {E : (σ → M k) → Submodule k (ι → k)}, Subbundle E →
    point k l (secs Λ P F) E = germ l fun i => Λ.Γ (F i) (Point.pi P E) := by
  refine (lined_of (.mk' ⊤ (fun E => germ l fun i => Λ.Γ (F i) (Point.pi P E)) (by simp) (fun f E G F a b c e => ?_) fun f E F a b e => ?_)
    rfl fun j => (LPoint.mk'_apply (Subbundle.line.comp _)).trans ?_).imp_right fun e _ _ _ b => by rw [e, LPoint.mk'_apply b]
  · simp only [(Point.pi P).inter f a b c e, Λ.Γ_inf, Λ.Sections_scalarComap, germ_inf, germ_kcomap]
  · obtain ⟨w, q⟩ := h.exists_scalarMap_eq_sections .zero f a b e
    rw [← germ_scalarMap, germ_eq]
    exact (o.tendsto.eventually_ge_atTop w).mono fun i l => by simpa using (q _ l (o.on i)).symm
  · simp only [h.on_distinct_sites.joint.pi_apply j Subbundle.line]; rfl

theorem Sharps.lined : Lined k l (secs Λ P F) := (h.lined' o).1
theorem Sharps.point_eq (b : Subbundle E) : point k l (secs Λ P F) E = germ l fun i => Λ.Γ (F i) (Point.pi P E) := (h.lined' o).2 b

theorem Sharps.poly_eq (N) : widths l F * poly k l (secs Λ P F) N = widths l F - (degree P N : Germ l ℝ) := by
  refine congrFun (((determinantal_poly k l _).map (.mulLeft _)).ext
    ((Determinantal.const _).sub ((Determinantal.hom (degree P)).map (.mk' Germ.const fun _ _ => rfl))) fun N n => ?_) N
  obtain ⟨ι, _, E, b, e⟩ := Vect.exists_sub k n
  rw [Square.poly_eq b e, h.point_eq o b, germRank_germ]
  refine Germ.coe_eq.2 ((o.tendsto.eventually_ge_atTop (degree P N)).mono fun i l => ?_)
  simpa [Λ.rk_Γ _ (h.off (o.on i) E), h.h0_eq b e]

end

variable (k) in
structure Model (N : Herm (σ ⊕ τ)) where
  {ι κ μ : Type}
  [finite₁ : Finite ι]
  [finite₂ : Finite κ]
  [finite : Finite μ]
  E₁ : (σ → M k) → Submodule k (ι → k)
  E₂ : (τ → M k) → Submodule k (κ → k)
  E : (σ ⊕ τ → M k) → Submodule k (μ → k)
  f : Matrix (ι × κ) μ k
  bundle₁ : Subbundle E₁
  bundle₂ : Subbundle E₂
  bundle : Subbundle E
  of_eq : Vect.of E = .L k (-N)
  mem (p q v) : v ∈ E (Sum.elim p q) ↔ act f v ∈ mixed (E₁ p) (E₂ q)

attribute [instance] Model.finite₁ Model.finite₂ Model.finite

variable (P Q) in
structure Axes (F G : Axis c) : Prop where
  on (j) : On F.sitesᶜ (Sum.elim P Q j line)
  on' (j) : On G.sitesᶜ (Sum.elim P Q j line)
  disjoint : Disjoint F.sites G.sites

variable {N : Herm (σ ⊕ τ)} {F G : Axis c}

theorem Axes.symm (a : Axes P Q F G) : Axes Q P G F := ⟨by simpa [and_comm] using a.on', by simpa [and_comm] using a.on, a.disjoint.symm⟩

theorem Axes.crossed (a : Axes P Q F G) (h : Sharps Λ (Sum.elim P Q)) (E : (σ → M k) → Submodule k (ι → k)) (E' : (τ → M k) → Submodule k (κ → k)) :
    Crossed Λ F G (Point.pi P E) (Point.pi Q E') :=
  ⟨⟨h.left.mem E, h.left.bundle_pi E⟩, ⟨h.right.mem E', h.right.bundle_pi E'⟩, h.left.on (fun j => On.inter (a.on (inl j)) (a.on' (inl j))) E,
    h.right.on (fun j => On.inter (a.on (inr j)) (a.on' (inr j))) E',
    separate_pi h.left.on_distinct_sites.joint h.right.on_distinct_sites.joint (fun j l => @h.on_distinct_sites (inl j) (inr l) inl_ne_inr) E E', a.disjoint⟩

variable (c) in
theorem exists_axis (P : σ → Point k L') {S : Set Site} (s : S.Countable) (w : ℝ) :
    ∃ F : Axis c, w ≤ F.width ∧ (∀ j, On F.sitesᶜ (P j line)) ∧ Disjoint S F.sites :=
  let ⟨_, t, o⟩ := exists_on_family fun j => P j line
  let ⟨F, l, d⟩ := Axis.exists_wide c (t.union s) w
  ⟨F, l, fun j => On.mono (o j) (Set.disjoint_union_left.1 d).1.subset_compl_right, (Set.disjoint_union_left.1 d).2⟩

variable (k) in
theorem nonempty_model (n : Effective N) : Nonempty (Model k N) :=
  let ⟨_, _, E, b, q⟩ := Vect.exists_sub k n
  let ⟨e⟩ := (b.comp _ morphism_elim).nonempty_pres
  ⟨⟨e.E₁, e.E₂, E, e.f, e.bundle₁, e.bundle₂, b, q, e.mem⟩⟩

theorem exists_point_line {K : Class L'} (φ : PHom K L') {P : Point k L'} (h : K (P line)) : ∃ Q : Point k L', Q line = φ (P line) := by
  have e {ι : Type} [Finite ι] (t : IntTerm ι) : t.eval (φ (P line)) = φ (t.eval (P line)) := by induction t <;> simp [*, IntTerm.mem _ K h]
  exact (exists_point_iff k).2 fun n => by rw [IntRule.Holds, e, e]; exact φ.mono (IntTerm.mem _ K h) (IntTerm.mem _ K h) (P.holds n)

namespace Model
variable (m : Model k N)

abbrev swap : Model k (push Sum.swap N) :=
  ⟨m.E₂, m.E₁, fun p => m.E fun j => p j.swap, m.f.submatrix Prod.swap id, m.bundle₂, m.bundle₁, m.bundle.comp _, of_comp m.bundle m.of_eq _, fun p q v => by
    rw [show (fun j : σ ⊕ τ => Sum.elim p q j.swap) = Sum.elim q p from Sum.elim_swap, m.mem]
    constructor <;> exact fun ⟨a, h, b, h', e⟩ => ⟨b ∘ Prod.swap, h', a ∘ Prod.swap, h, funext fun p => (add_comm ..).trans (congrFun e p.swap)⟩⟩

theorem apply {L : Lin} [Module k L.M] [Linear k L] (R : LPoint (σ ⊕ τ → M k) L) [R.Full] :
    R m.E = mix m.f (R fun p => m.E₁ fun j => p (inl j)) (R fun p => m.E₂ fun j => p (inr j)) :=
  .trans (by congr with p : 1; congr; ext (_ | _) <;> rfl) <| R.pres_eq (φ := fun p j => p (inl j)) (ψ := fun p j => p (inr j)) (by fun_prop) (by fun_prop)
    (m.bundle.comp _ morphism_elim) ⟨m.ι, m.κ, m.E₁, m.E₂, m.f, m.bundle₁, m.bundle₂, m.mem⟩

theorem pi_eq (h : Joint (Sum.elim P Q)) : Point.pi (Sum.elim P Q) m.E = mix m.f (Point.pi P m.E₁) (Point.pi Q m.E₂) := by
  rw [m.apply, show Point.pi P = _ from h.pi_comp inl, show Point.pi Q = _ from h.pi_comp inr, LPoint.map_apply _ _ m.bundle₁, LPoint.map_apply _ _ m.bundle₂]

theorem poly_eq {A : σ → I → L'.Sub (Fin 4)} {B : τ → I → L'.Sub (Fin 4)} (h : Lined k l (Sum.elim A B)) {X Y} (a : point k l A m.E₁ = germ l X)
    (b : point k l B m.E₂ = germ l Y) : poly k l (Sum.elim A B) N = ↑fun i => rk (mix m.f (X i) (Y i)) := by
  rw [Square.poly_eq m.bundle m.of_eq, m.apply, h.point_comp inl m.bundle₁, h.point_comp inr m.bundle₂, elim_comp_inl, elim_comp_inr, a, b, ← germRank_germ]
  simp only [mix, germ_kcomap, germ_sup, germ_left, germ_right]

variable (Λ P Q F) in
abbrev V : L'.Sub m.μ := mix m.f (Λ.Γ F (Point.pi P m.E₁)) (Point.pi Q m.E₂)

variable (h : Sharps Λ (Sum.elim P Q))
include h

theorem rk_le (o : ∀ j, On F.sitesᶜ (Sum.elim P Q j line)) (p : Profile ψ) (l : w ≤ F.width) :
    F.width * rk (m.V Λ P Q F ⊓ (Λ.emb (F.K ψ ⊓ F.T w)).pow m.μ) ≤ max (w - mass ψ - degree P (block inl N)) 0 := by
  choose! S u v using fun a b (n : a ≠ b) => h.on_distinct_sites n
  have d := eventually_all.2 fun j => eventually_dom (h.right.sharp j).mem
  have on (S) : ∀ᶠ y in c.generic, ∀ j, On S (Q j line) → On S (frozen Λ y (Q j line)) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 (on_frozen (h.right.sharp j).mem)
  refine (eventually_const (f := c.generic)).1 ?_
  filter_upwards [rk_mix_le m.f (h.left.off (fun j => o (inl j)) m.E₁) (h.right.off (fun j => o (inr j)) m.E₂) p l, d,
    eventually_eval (frozen_keeps Λ) d (formula m.E₂), eventually_all.2 fun a => eventually_all.2 fun b => (on (S a b)).and (on (S a b)ᶜ)] with y le d e on
  choose R r using fun j => exists_point_line (frozen Λ y).toPHom (d j)
  have n (j) : Λ.C (R j line) := r j ▸ const_frozen (d j)
  have key {S} (s : ∀ j, On S (Q j line) → On S (frozen Λ y (Q j line))) : ∀ a, On S (Sum.elim P Q a line) → On S (Sum.elim P R a line) := by simpa [r]
  have s : Sharps Λ (Sum.elim P R) := ⟨Sum.forall.2 ⟨h.left.sharp, fun j => sharp_of_const (n j)⟩,
    fun a b n => ⟨S a b, key (on a b).1 a (u a b n), key (on a b).2 b (v a b n)⟩⟩
  have q : frozen Λ y (Point.pi Q m.E₂) = Point.pi R m.E₂ := by
    simp only [h.right.on_distinct_sites.joint.pi_eq_eval, s.right.on_distinct_sites.joint.pi_eq_eval, r]; exact e.2
  have z (j a) := pairing_const (Λ.C_le_neutral (n j)) (s.sharp a).isBundleLine
  have d : degree (Sum.elim P R) N = degree P (block inl N) := Complex.ofReal_injective (by simp at z; simp [s.degree_eq, h.left.degree_eq, z])
  rwa [q, ← m.pi_eq s.on_distinct_sites.joint, s.h0_eq m.bundle m.of_eq, d] at le

theorem h0_sub_le (o : ∀ j, On F.sitesᶜ (Sum.elim P Q j line)) (p : Profile ψ) (l : mass ψ + degree P (block inl N) ≤ F.width) {s t : ℝ} (le : s ≤ t) :
    F.width * (h0 ⊥ (m.V Λ P Q F ⊓ (Λ.emb (F.K ψ)).pow m.μ) t - h0 ⊥ (m.V Λ P Q F ⊓ (Λ.emb (F.K ψ)).pow m.μ) s) ≤
      (F.width - mass ψ - degree P (block inl N)) * (t - s) := by
  have r := m.rk_le h o p le_rfl
  rw [F.T_width, inf_top_eq, max_eq_left (by linarith)] at r
  nlinarith [h0_le_add' (m.V Λ P Q F ⊓ (Λ.emb (F.K ψ)).pow m.μ) le, F.width_pos]

theorem hodge (a : Axes P Q F G) (p : OpenProfile ψ) (b : Bdl (F.K ψ)) (l : mass ψ + degree P (block inl N) ≤ F.width)
    (l' : comass ψ + degree Q (block inr N) ≤ G.width) : F.width * h0 ⊥ (m.V Λ P Q F ⊓ (Λ.emb (F.K ψ)).pow m.μ) G.width ≤
      (F.width - mass ψ - degree P (block inl N)) * (G.width - comass ψ - degree Q (block inr N)) := by
  have q := m.h0_sub_le h a.on p.profile l l'
  rwa [(a.crossed h _ _).h0_eq_zero m.f p b l', sub_zero, ← sub_sub] at q
  have r := m.swap.rk_le h.swap a.symm.on p.adj.profile l'
  rw [show block inl (push Sum.swap N) = block inr N by rw [push_swap]; rfl, V, mix_swap] at r
  exact rk_eq_zero.1 (le_antisymm (le_of_mul_le_mul_left (r.trans (by simp)) G.width_pos) (rk_nonneg _))

end Model
end GaussianFoundations.Points.Square
