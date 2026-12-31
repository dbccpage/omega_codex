import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Fibre
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.FibreEigenvalue
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinetti

noncomputable section
namespace SteinbergForms.Absolute.Valued
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open GaussianFoundations.Laurent (Op Sym Lies Nominal exists_lies)
open SteinbergRankThree.Bundles.DeFinettiTheory (IsOrbits State)
variable {R : Type} [Ring R] {F N : Lin} {ι κ : Type} [Finite ι] [Finite κ] {ϖ : R} {Y : Subs R ι} {Z : Subs R κ} {U V : Set Site}

theorem exists_sited [Sited F] [Ranked N] (q : Spec F N)
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (g X), rk ((q (perm g X)).comap f) = rk ((q X).comap f)) :
    ∃ (G : Lin) (_ : Sited G) (i : Emb G N) (x : Galois.Point F G), ∀ {ι : Type} [Finite ι] (X : F.Sub ι), i (x X) = q X := by
  let s : State F := ⟨N, q.toLax, h⟩
  obtain ⟨G, _, i, e⟩ := s.isOrbits.exists_sited
  choose ψ p using fun (ι : Type) [Finite ι] (X : F.Sub ι) => (e _).1 (s.orbits_value X)
  have r (ι : Type) [Finite ι] (X) : i (ψ ι X) = s.φ X := by simpa using p ι X 1
  exact ⟨G, ‹_›, i, ⟨⟨⟨fun X => ψ _ X, i.eq_iff.1 (by simp [r]), i.eq_iff.1 (by simp [r]), fun l => i.le_iff.1 (by simpa [r] using s.φ.le_comap l)⟩,
    fun X => (i.rk_eq _).symm.trans ((congrArg rk (r _ X)).trans (q.rk_eq X))⟩, fun g X => i.eq_iff.1 ((r ..).trans (p ..).symm)⟩, r _⟩

theorem exists_action [Ranked F] [Ranked N] (i : Emb F N) (a : R →+* Op N) (h : ∀ r, ∃ X, i X = (a r).graph) :
    ∃ b : R →+* Op F, ∀ r, i (b r).graph = (a r).graph := by
  choose X e using h
  choose b q using fun r => (Op.exists_graph (Γ := X r)).2 ⟨i.eq_iff.1 (by simp [e]), i.eq_iff.1 (by simp [e])⟩
  have m r : Op.mapHom i.toHom (b r) = a r := Op.graph_inj.1 (by simp [q, e])
  have inj : Function.Injective (Op.mapHom i.toHom) := fun x y h => by simpa using congrArg Op.graph h
  exact ⟨.mk' ⟨⟨b, inj (by simp only [m, _root_.map_one])⟩, fun _ _ => inj (by simp only [m, map_mul])⟩
    fun _ _ => inj (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, m, map_add]), fun r => (congrArg _ (q r)).trans (e r)⟩

theorem lax_tens_le (φ : Lax F N) (X : F.Sub ι) (Y : F.Sub κ) : φ (X.tens Y) ≤ (φ X).tens (φ Y) := by
  simpa only [φ.map_left, φ.map_right] using! φ.inf_le (X.left κ) (Y.right ι)

variable [MulSemiringAction Sym R]

namespace Fibre
variable (Φ : Fibre ϖ)

theorem mono {Z} (l : ∀ T, Y T ≤ Z T) : Φ.q Y ≤ Φ.q Z := by simpa using Φ.le_comap (f := 1) (Y := Y) (Z := Z) (by simpa)

theorem le_of_le (y : IsFormula .univ Y) (z : IsFormula .univ Z) {f} (l : Y Φ.L ≤ (Z Φ.L).comap f) : Φ.q Y ≤ (Φ.q Z).comap f :=
  (eq_of_le_of_rk_le (Φ.mono (Y := fun T => Y T ⊓ (Z T).comap f) fun _ => inf_le_left)
    (by rw [Φ.rk_eq y, Φ.rk_eq (y.inf_comap z f), inf_eq_left.2 l])).ge.trans (Φ.le_comap fun _ => inf_le_right)

variable [Exchangeable R]

theorem rk_tens (v : V.Countable) (u : U.Countable) (d : Disjoint V U) (y : IsFormula {a | Lies V a} Y) (z : IsFormula {a | Lies U a} Z) :
    rk ((Y Φ.L).tens (Z Φ.L)) = rk (Y Φ.L) * rk (Z Φ.L) := by
  refine y.tight (fun a m => z.stable (fun b n => Exchangeable.commute (Lies.apart m n d)) _) ?_
  rintro ι _ _ ⟨Y, y, rfl⟩
  obtain ⟨X, x, e⟩ := (Φ.L.formulas .univ).tens ⟨Y, y.univ, rfl⟩ ⟨Z, z.univ, rfl⟩
  rw [← e, ← Φ.rk_eq x]
  refine (rk_mono fun w m => mem_tens.2 ⟨fun k => ?_, fun i => ?_⟩).trans (Φ.tens_le v u d y z)
  · simpa using Φ.le_of_le x y.univ (f := .pull (·, k)) (fun _ => by simp +contextual [e]) m
  · simpa using Φ.le_of_le x z.univ (f := .pull (i, ·)) (fun _ => by simp +contextual [e]) m

theorem exists_field : ∃ (F : Lin) (_ : Tensor F) (i : Emb F Φ.L.N) (G : Lin) (_ : Sited G) (j : Emb G Φ.G) (x : Galois.Point F G),
    (∀ {ι κ : Type} [Finite ι] [Finite κ] {X : F.Sub ι} {Y : F.Sub κ}, Indep X Y → rk ((x X).tens (x Y)) = rk X * rk Y) ∧
    ∀ {ι : Type} [Finite ι] {Y : Subs R ι}, IsFormula .univ Y → ∃ X, (∀ g, i (perm g X) = Y (Φ.L.copy g)) ∧ j (x X) = Φ.q Y := by
  have one {ι : Type} [Finite ι] {Y : Subs R ι} {s} (y : IsFormula s Y) : Y (Φ.L.copy 1) = Y Φ.L := y.agree (e' := .id R) (by simp) _
  have mul {ι : Type} [Finite ι] {Y : Subs R ι} {s} (y : IsFormula s Y) (g h) : Y (Φ.L.copy (g * h)) = Y ((Φ.L.copy g).copy h) :=
    y.agree (e' := (MulSemiringAction.toRingHom _ _ g).comp (MulSemiringAction.toRingHom _ _ h)) (by simp [mul_smul]) _
  have sites {ι : Type} [Finite ι] {Y : Subs R ι} (y : IsFormula .univ Y) : ∃ S : Set Site, S.Countable ∧ IsFormula {a | Lies S a} Y :=
    let ⟨s, y⟩ := y.exists_finset; (exists_lies fun a : s => a.1).imp fun _ h => ⟨h.1, y.mono fun a m => h.2.apply ⟨a, m⟩⟩
  let P : Families fun _ : Sym => Φ.L.N :=
    ⟨fun X => ∃ Y, IsFormula .univ Y ∧ ∀ g, X g = Y (Φ.L.copy g), ⟨_, IsKernel.top.formula, fun _ => rfl⟩,
      fun ⟨_, x, e⟩ ⟨_, y, e'⟩ => ⟨_, x.inf y, by simp [e, e']⟩, fun {_ _ _ _ f _} ⟨_, x, e⟩ => ⟨_, x.map f, by simp [e]⟩,
      fun {_ _ _ _ f _} ⟨_, x, e⟩ => ⟨_, x.comap f, by simp [e]⟩⟩
  obtain ⟨F, _, i, e⟩ := IsOrbits.exists_sited (P := P) ⟨fun h ⟨_, y, e⟩ => ⟨_, y.pull _ (Set.mapsTo_univ ..), fun g => (e _).trans (mul y g h)⟩,
    fun ⟨_, y, e⟩ g => by rw [e, e, y.rk_copy, y.rk_copy],
    fun ⟨_, y, e⟩ => (sites y).imp fun _ h => ⟨h.1, fun g f => by rw [e, e]; exact h.2.agree (fun a m => by simpa using Lies.fixed m f) _⟩⟩
  let Rep {ι : Type} [Finite ι] (S) (X : F.Sub ι) (Y : Subs R ι) := IsFormula {a | Lies S a} Y ∧ ∀ g, i (perm g X) = Y (Φ.L.copy g)
  have rep (ι : Type) [Finite ι] (X : F.Sub ι) : ∃ S Y, S.Countable ∧ Rep S X Y :=
    let ⟨Y, y, e⟩ := (e _).2 ⟨X, fun _ => rfl⟩; let ⟨S, c, y⟩ := sites y; ⟨S, Y, c, y, e⟩
  choose S A c rep using rep
  have val {ι : Type} [Finite ι] {S} {X : F.Sub ι} {Y} (h : Rep S X Y) : i X = Y Φ.L := by simpa [one h.1] using h.2 1
  have copy {ι : Type} [Finite ι] {S} {X : F.Sub ι} {Y} (h : Rep S X Y) (g : Sym) : Rep (g '' S) (perm g X) fun T => Y (T.copy g) :=
    ⟨h.1.pull _ fun a m => Lies.image m g, fun k => by rw [← perm_mul, h.2, mul h.1]⟩
  have apart {ι κ : Type} [Finite ι] [Finite κ] {X : F.Sub ι} {X' : F.Sub κ} (h : Indep X X') :
      ∃ V U Y Z, V.Countable ∧ U.Countable ∧ Disjoint V U ∧ Rep V X Y ∧ Rep U X' Z := by
    obtain ⟨V, U, v, u, d, o, o'⟩ := h.exists_countable
    obtain ⟨g, h, f, f', d⟩ := Site.exists_move_apart v u (c _ X) (c _ X') d
    have a := copy (rep _ X) g; have b := copy (rep _ X') h
    rw [On.fixed o f] at a; rw [On.fixed o' f'] at b
    exact ⟨_, _, _, _, (c ..).image g, (c ..).image h, d, a, b⟩
  let _ : Tensor F := ⟨fun {_ _ _ _ S X X'} o o' => by
    obtain ⟨V, U, Y, Z, v, u, d, y, z⟩ := apart ⟨S, o, o'⟩
    rw [← i.rk_eq, ← i.rk_eq X, ← i.rk_eq X', tens, i.map_inf, i.map_left, i.map_right, val y, val z]; exact Φ.rk_tens v u d y.1 z.1⟩
  have r {ι : Type} [Finite ι] (X : F.Sub ι) : rk (Φ.q (A ι X)) = rk X := by rw [Φ.rk_eq (rep ..).1.univ, ← val (rep ..), i.rk_eq]
  let q : Spec F Φ.G := ⟨⟨fun X => Φ.q (A _ X), rk_eq_card.1 (by simp [r]), rk_eq_zero.1 (by rw [r, rk_bot]), fun l =>
    Φ.le_of_le (rep ..).1.univ (rep ..).1.univ (by rw [← val (rep ..), ← val (rep ..)]; exact i.le_comap l)⟩, r⟩
  have eq {ι : Type} [Finite ι] {S} {X : F.Sub ι} {Y} (h : Rep S X Y) : q X = Φ.q Y := eq_of_le_of_rk_le
    (by simpa using! Φ.le_of_le (f := 1) (rep _ X).1.univ h.1.univ (by simp [← val h, ← val (rep ..)])) (by simp [Φ.rk_eq h.1.univ, ← val h])
  obtain ⟨G, _, j, x, h⟩ := exists_sited q fun f g X => eq (copy (rep _ X) g) ▸ Φ.symm f g (rep ..).1.univ
  refine ⟨F, ‹_›, i, G, ‹_›, j, x, fun {_ _ _ _ X X'} k => le_antisymm ?_ ?_, fun {_ _ Y} y => ?_⟩
  · obtain ⟨V, U, Y, Z, v, u, d, y, z⟩ := apart k
    rw [← j.rk_eq, ← i.rk_eq X, ← i.rk_eq X', tens, j.map_inf, j.map_left, j.map_right, h, h, eq y, eq z, val y, val z]; exact Φ.tens_le v u d y.1 z.1
  · obtain ⟨S, o, o'⟩ := k
    rw [← Tensor.rk_tens o o', ← x.rk_eq]; exact rk_mono (lax_tens_le ..)
  · obtain ⟨X, e⟩ := (e _).1 ⟨Y, y, fun _ => rfl⟩
    obtain ⟨S, -, y⟩ := sites y
    exact ⟨X, e, (h X).trans (eq ⟨y, e⟩)⟩

end Fibre

variable (ϖ) in
structure Place where
  (F Ω : Lin)
  [tensor : Tensor F]
  [complete : Complete F]
  [tensor' : Tensor Ω]
  [complete' : Complete Ω]
  act : R →+* Op F
  point : Galois.Point F Ω
  act_smul (g : Sym) (a) : act (g • a) = g • act a
  integral (a) : (point (act a).graph).comap .inr = ⊥
  zero : point (act ϖ).graph ≤ ker .snd
  ne_zero : act ϖ ≠ 0
attribute [instance] Place.tensor Place.complete Place.tensor' Place.complete'

theorem Tower.place [Exchangeable R] (H : Tower ϖ) (fix : Lies ∅ ϖ) : Nonempty (Place ϖ) := by
  obtain ⟨H, last⟩ := H.exists_last
  obtain ⟨Φ⟩ := last.fibre fix
  obtain ⟨F, _, i, G, _, j, x, c, h⟩ := Φ.exists_field
  choose X e q using fun a => h (IsKernel.graph (Set.mem_univ a)).formula
  have e₁ a : i (X a) = (Φ.L.act a).graph := by simpa using e a 1
  obtain ⟨ρ, r⟩ := exists_action i Φ.L.act fun a => ⟨_, e₁ a⟩
  obtain rfl : X = fun a => (ρ a).graph := funext fun a => i.eq_iff.1 (by rw [r, e₁])
  obtain ⟨Ω, _, _, z, -, le, sup⟩ := RankTwoForms.Eigen.exists_eigenpoint (I := Unit) (α := fun _ => Unit) (β := fun _ => Unit) c 0 (fun _ => 0) fun _ => ⊥
  have up {ι : Type} [Finite ι] (X : F.Sub ι) : z.upow (hyperfilter ℕ) (udiag _ F X) = udiag _ Ω (z X) := Point.uprod_udiag ..
  refine ⟨_, _, (Op.mapHom (udiag (hyperfilter ℕ) F).toHom).comp ρ, z.upow _, fun g a => Op.graph_inj.1 ?_, fun a => ?_, ?_, fun h => Φ.ne_zero ?_⟩
  · simp [show (ρ (g • a)).graph = perm g (ρ a).graph from i.eq_iff.1 ((r _).trans (e a g).symm), SitedFieldEmbedding.map_perm]
  · have pole {N : Lin} [Ranked N] {X : N.Sub (Unit ⊕ Unit)} (r : rk X = 1) :
        (X.comap .inr = ⊥ ↔ X ⊓ .prod ⊥ ⊤ = ⊥) ∧ (X ⊓ .prod ⊥ ⊤ = ⊥ ↔ X ⊔ .prod ⊥ ⊤ = ⊤) := by
      have := rk_sup_add_inf X (.prod ⊥ ⊤)
      refine ⟨?_, by rw [← rk_eq_zero, ← rk_eq_card]; simp [r, -rk_eq_zero] at this ⊢; grind⟩
      simp only [← le_bot_iff, SetLike.le_def, (Equiv.sumArrowEquivProdArrow Unit Unit N.M).symm.surjective.forall]
      simp only [Prod.forall, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk]
      exact ⟨fun h u w ⟨m, n⟩ => by obtain rfl : u = 0 := (by simpa using n); simp [show w = 0 from h (by simpa using m)],
        fun h w m => by simpa [funext_iff] using h 0 w (by simpa [funext_iff] using m)⟩
    have ⟨a₁, a₂⟩ := pole (X := x (ρ a).graph) (by simp)
    have ⟨b₁, b₂⟩ := pole (X := z (ρ a).graph) (by simp)
    have d := a₁.1 (j.eq_iff.1 (by simpa [q] using Φ.integral a))
    have := b₁.2 (b₂.2 (by simpa [eq_comm] using sup (X := (ρ a).graph) (Y := .prod ⊥ ⊤) (U := ⊤) (V := ⊥) (by simp [a₂.1 d]) (by simp [d])))
    rw [RingHom.comp_apply, Op.mapHom_apply, Op.graph_map, up, ← Hom.map_comap, this, Lax.map_bot]
  · rw [RingHom.comp_apply, Op.mapHom_apply, Op.graph_map, up]
    simpa using (udiag (hyperfilter ℕ) Ω).le_comap (le (f := .snd) (X := (ρ ϖ).graph) (Y := ⊥) (j.le_iff.1 (by simpa [q] using Φ.zero)))
  · have : ρ ϖ = 0 := by simpa using congrArg Op.graph (h.trans (map_zero (Op.mapHom (udiag (hyperfilter ℕ) F).toHom)).symm)
    rw [← Op.graph_inj, ← r, this, ← Op.graph_map, ← Op.mapHom_apply, map_zero]

end SteinbergForms.Absolute.Valued
