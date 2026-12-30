import Gln.GaussianModel.RationalPoints.Construction.Peeling.MixtureDirections

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  {V : Vars c} {X Y : L.Sub ι}

variable (ι c) in
abbrev Fibres.single : Fibres ι c (L.Sub ι) where
  Pt := Unit
  l := ⊤
  fib X _ := X
  fib_sup := by simp
  fib_inf := by simp
  fib_rk := by simp
  exists_on X := by simpa using GaussianFoundations.exists_on X
  exists_const := by simp
  exists_copy := by simp
  exists_ev := by simp
  exists_tr := by simp
  exists_back {_ _ _ _ A} _ := ⟨A (), .of_forall fun _ => rfl⟩
  exists_Γ := by simp

namespace Fibres

theorem one {P : Unit → Prop} (h : ∀ᶠ p in ⊤, P p) : P () := h ()
@[simp] theorem single_map (φ) : (single ι c).map φ X = φ X := (single ι c).general ((single ι c).is_of (A := fun _ => φ X) ⟨φ X, .of_forall fun _ => rfl⟩).1
@[simp] theorem single_const : (single ι c).const X = X := single_map (X := X) id
@[simp] theorem single_copy (g) : (single ι c).copy g X = perm g X := single_map _
@[simp] theorem single_tr (y D) : (single ι c).tr V y D X = V.tr y D X := single_map _
@[simp] theorem single_ev (D) : (single ι c).ev V D X = V.ev D X := single_map _
@[simp] theorem single_times (p A) : (single ι c).times p A X = p.times A X := by simp [times, Spectator.times]
@[simp] theorem single_sec (F w) : (single ι c).sec F w X = F.Γ X ⊓ (F.T w).pow ι := by simp [sec]
@[simp] theorem single_atPoint (F w g k) : (single ι c).atPoint V F w g k X = X ⊓ (F.T w).pow ι ⊔ V.amb.pow ι ⊓ (g.J k F ⊓ F.T w).pow ι := by simp [atPoint]
@[simp] theorem single_moving (D) (b : Pole c) : (single ι c).moving V D b.B X Y = b.sheaf (V.ev D X) (V.ev D Y) := by simp [moving, Pole.sheaf]
@[simp] theorem single_off (b) : (single ι c).Off b V X Y ↔ b.Off V X Y := by simp [Off, Pole.Off, Fibres.LiesOnSites₂, All]

variable [c.Spectral]

@[simp] theorem single_deg (x) : (single ι c).deg V x = V.deg x := funext fun _ => common_eq _ (.of_forall fun _ => rfl)
@[simp] theorem single_h0 (x) : (single ι c).h0 V x X Y = V.h0 x X Y := common_eq _ (.of_forall fun _ => rfl)

variable [c.spectrum.Growth]

theorem single_h1 (x) (h : V.SubsheafClass X) (k : V.SubsheafClass Y) : (single ι c).h1 V x X Y = V.h1 x X Y := by ext a; simp [Fibres.h1, ← V.h0_sub_h1 h k]

instance : (single ι c).Gridded where
  exists_h0 _ := by simp
  grid {V D F X Y Q w η} ℓ f h k le o b l p := by
    obtain ⟨x, x₁, x₂⟩ : V.SubsheafClass X ∧ F.Off (V.ev D X) ∧ Bdl (V.ev D X) := general _ h
    obtain ⟨y, y₁, y₂⟩ : V.SubsheafClass Y ∧ F.Off (V.ev D Y) ∧ Bdl (V.ev D Y) := general _ k
    have O : F.Off (V.ev D X ⊔ V.ev D Y ⊓ Q.pow ι) := by in_class
    have dom {κ : Type} [Finite κ] {A : L.Sub κ} (h : F.Off A) : ∀ᶠ g in Grid.thin c, ∀ k, g.y.Dom (c.tr (Grid.offset Z k) A) :=
      Grid.tendsto_y.eventually (eventually_countable_forall.2 fun k => c.eventually_dom (c.alg_tr (Grid.offset Z k) h.1))
    filter_upwards [Grid.exc_sections_grid_le O p, Grid.rk_le x₁ O ⟨x₂, by in_class, le_sup_left⟩ ℓ p, Grid.val_ev f x, Grid.val_ev f y, dom x₁, dom y₁, dom o] with g E K e e' d₁ d₂ d₃
    refine .of_forall fun _ => ⟨fun k => ?_, fun m n => by simpa [e] using K (.range m) ∅ (by simp) (by simpa) w l⟩
    have := x₁.1; have := y₁.1; have := o.1; have := d₁ k; have := d₂ k; have := d₃ k
    convert E k using 3
    rw [← e, ← e']; unfold Grid.val
    rw [(c.tr _).map_sup, (c.tr _).map_inf, (c.tr _).map_pow, g.y.emb.map_sup, g.y.emb.map_inf, g.y.emb.map_pow] <;> in_class

theorem singleFibre_probe_eq (v) : (single ι c).probe V v = V.single ι v := by ext <;> simp

end Fibres

namespace Mixture
variable [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ] (P : Mixture c σ) (s : Finset (Axis c)) (φ : σ → c.spectrum.N)

variable (ι) in
abbrev dir : Direction (.single ι c) s := .mix P.p P.pos fun i => .probe _ s (P.v i) (φ i)

variable {s}

theorem mix_single : (Fibres.single ι c).mix P.p P.pos V (fun i => V.single ι (P.v i)) = V.mix ι P := by ext <;> simp [Vars.mix]
theorem dir_base (e : V.axes ⊆ s) : (P.dir ι s φ).D V = V.mix ι P := by simp only [Direction.mix_D, Direction.probe_D_eq_of_axes_subset e, Fibres.singleFibre_probe_eq, mix_single]

theorem dir_new {F w} (n : V.New F w) (e : s = V.axes) : (P.dir ι s φ).D n.vars = n.vars.mix ι ⟨P.p, fun i => Function.update (P.v i) F (φ i), P.pos⟩ := by
  simp only [Direction.mix_D, Direction.probe_D_newVars_eq_update n e, Fibres.singleFibre_probe_eq, ← mix_single]

end Mixture
end GaussianFoundations.Points.Construction.Peel
