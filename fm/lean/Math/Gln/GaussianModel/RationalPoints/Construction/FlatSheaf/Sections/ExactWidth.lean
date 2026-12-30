import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.VanishingLowersWidth
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PerspectiveTranslates
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] {k : Type} [Field k] [Module k L.M] [Scalars k L]
  [c.C.toClass.HasScalars k]

namespace Spot
variable (σ : Spot c U) (θ : ShiftEquivariantMap U c.spectrum.N) (s : Finset ℕ) {w a : ℝ} {T : Set Site} {X : L.Sub ι}

@[reducible] def piece : Piece c (U × N) := ⟨σ.vars, σ.probe N θ, σ.Φ s σ.P.lo, σ.Φ s σ.P.hi, .comap .fst σ.P.form, fun p => by
  rw [testMap_eq_update]; exact subquotient_values (fun _ => σ.has_lo) (fun _ => σ.has_hi) (fun _ => σ.P.subq _) _⟩

open Classical in
def exactWidth (a : ℝ) : ℝ := if σ.Narrows s (σ.width a) then σ.width a else σ.w

@[reducible] def exact (a : ℝ) : Spot c U := σ.narrow (σ.exactWidth s a) (by unfold exactWidth; split_ifs with h; exacts [h.lt, σ.lt_w])
  (by unfold exactWidth; split_ifs with h; exacts [h.spot.w_lt, σ.w_lt])

variable {σ s}

omit [c.spectrum.Growth] in
theorem Has.narrow (h : σ.Has X) {l l'} : (σ.narrow w l l').Has X := ⟨h.1, h.2⟩

omit [c.spectrum.Growth] in
theorem Narrows.exactWidth_eq (h : σ.Narrows s (σ.width a)) : σ.exactWidth s a = σ.width a := ite_eq_left h

variable (l : σ.S ⊆ T) (l' : σ.F.sites ⊆ T) (o : On T σ.pole.B)
include l l' o

theorem Narrows.moves (h : σ.Narrows s w) : (h.spot.piece N θ s).Moves (σ.piece N θ s) T h.up :=
  have r : σ.Room s := h.room.trans_le h.le
  have hi := h.up_values fun _ => σ.has_hi
  { le := hi.trans_le inf_le_left
    inf := by
      refine (congrArg (· ⊓ _) hi).trans (.trans ?_ (h.up_values fun _ => σ.has_lo).symm)
      rw [inf_right_comm, inf_eq_right.2 (σ.piece N θ s).lo_le_hi]
    size := by
      have a := rk_values (fun _ => σ.has_hi) r; have b := rk_values (fun _ => h.spot.has_hi) h.room
      simp only [Piece.bot, pow_unit] at a b
      exact (sub_eq_of_eq_add' a).trans (sub_eq_of_eq_add' b).symm
    form := rfl
    deg x := by
      simp only [testMap_eq_update]
      exact (deg_values (fun _ => σ.has_lo) (fun _ => σ.has_hi) (fun _ => σ.P.subq _) r _).trans
        (deg_values (fun _ => h.spot.has_lo) (fun _ => h.spot.has_hi) (fun _ => σ.P.subq _) h.room _).symm
    sh := h.sh_up
    surjective y le := (h.fits.exists_tr_eq σ.good.general (h.wide_eq.symm ▸ y) (le.trans (pow_mono (h.up.mono (h.spot.piece N θ s).fin_hi.moving_of_has
      (Vars.moving_of_subsheaf (Vars.subsheaf_ambient _)) (by simpa using ((h.spot.piece N θ s).subq 0).le_ambient_pow))))).imp fun _ x => ⟨x.1, x.2.2⟩
    on_iff := h.on_up (σ.new.vars_sites.trans_subset (Set.union_subset l' (σ.subset.trans l)))
    on_hi := on_values (fun _ => h.spot.has_hi) l l' o
    on_lo := on_values (fun _ => σ.has_lo) l l' o
    agree _ _ _ := h.agree _ }

variable (σ s a k) in
theorem exists_iso : ∃ e : ((σ.exact s a).piece N θ s).Iso k (σ.piece N θ s) T, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, σ.Has X →
    e.up ((σ.exact s a).Φ s X) = σ.Φ s X ∧ (σ.P.vars.Fin (σ.P.probe σ.x) X → e.up ((σ.exact s a).Ψ s a X) = σ.Ψ s a X) := by
  by_cases h : σ.Narrows s (σ.width a)
  · rw [show σ.exact s a = h.spot by simp only [exact, h.exactWidth_eq]]
    have : h.up.KeepsScalars k := ⟨fun a => ⟨Class.scalar _ a, Vars.tr_rat (Class.scalar _ a)⟩⟩
    have m := h.moves N θ l l' o
    refine ⟨m.iso k, fun {ι _ X} x => ⟨?_, fun f => ?_⟩⟩ <;> simp only [Piece.Moves.iso_up]
    · have le := Φ_mono (s := s) x σ.has_top x.le_top
      have := m.inf_sup (Y := σ.Φ s X) ⟨sh_values fun _ => x, pow_Φ_lo.trans_le (Φ_mono σ.has_bot x x.bot_le), le.trans pow_Φ_hi.ge⟩
      rwa [Piece.top, pow_Φ_hi, h.up_values fun _ => σ.has_top, ← inf_assoc, inf_eq_left.2 le, ← h.up_values fun _ => x] at this
    · have v {X : L.Sub ι} (x : σ.Has X) : h.spot.vars.Mov (h.spot.Φ s X) := Vars.moving_of_subsheaf (sh_values fun _ => x.narrow)
      have u := Vars.moving_of_subsheaf (h.up_sec x f).1
      rw [Ψ, van_eq_top (σ := h.spot) rfl, Lin.Sub.pow_top, inf_top_eq, induce, PHom.map_sup _ (Class.inf _ u (v σ.has_top)) (v σ.has_bot),
        PHom.map_inf _ u (v σ.has_top), (h.up_sec x f).2, h.up_values fun _ => σ.has_top, h.up_values fun _ => σ.has_bot, ← inf_inf_distrib_right,
        show (σ.piece N θ s).bot = σ.Φ s (σ.P.bot : L.Sub ι) from pow_Φ_lo, sup_assoc]
      exact congrArg₂ _ (inf_right_comm ..) (sup_eq_right.2 inf_le_left)
  · rw [show σ.exact s a = σ by simp only [exact, exactWidth, ite_eq_right h]]
    exact ⟨.refl .., fun _ => ⟨rfl, fun _ => rfl⟩⟩

end Spot

namespace Master
variable [FiniteDimensional ℝ U] {W : Stages c U I} (M : Master W) (s : M.Part) (a : ℝ) {𝒰 : Ultrafilter I} {A : ℝ} {X : W.Family ι}

abbrev exactSpot (i : M.Index I) (j : (W i.1).J) : Spot c U := (M.spot i j).exact (s i j) a

private theorem axis_subset (m) : (M.F m).sites ⊆ W.sites ∪ M.sites := (M.subset _).trans Set.subset_union_right
private theorem on_pole (m) : On (W.sites ∪ M.sites) (M.pole m).B := On.mono (M.on _) fun _ h => .inr h.1

@[reducible] def change : (M.stages N s).Change where
  piece i j := (M.exactSpot s a i j).piece N ((M.round i.1 j).kappaMap M.x) (s i j)
  subset := (M.stages N s).subset
  on_lo i j := Spot.on_values (fun _ => (M.exactSpot s a i j).has_lo) Set.subset_union_left (M.axis_subset _) (M.on_pole _)
  on_hi i j := Spot.on_values (fun _ => (M.exactSpot s a i j).has_hi) Set.subset_union_left (M.axis_subset _) (M.on_pole _)

abbrev exact : Stages c (U × N) (M.Index I) := (M.change N s a).stages

abbrev exactΦ (X : W.Family ι) (i : M.Index I) (j : (W i.1).J) : L.Sub ι := (M.exactSpot s a i j).Φ (s i j) (X i.1 j)
abbrev exactΨ (X : W.Family ι) (i : M.Index I) (j : (W i.1).J) : L.Sub ι := (M.exactSpot s a i j).Ψ (s i j) a (X i.1 j)

variable {M N s a}

theorem HasDegree.eventually_narrows (d : M.HasDegree s A) (free : ∀ i j, (M.spot i j).Free (s i j) a) (n) :
    ∀ᶠ m in atTop, ∀ᶠ γ in M.𝒱, ∀ j, (M.spot (n, m, γ) j).Narrows (s (n, m, γ) j) ((M.spot (n, m, γ) j).width a) := by
  simp only [eventually_all]
  intro j
  let b := a - (W n j).form M.x + (W n j).vars.ν ((W n j).vars.lift ((W n j).probe M.x))
  filter_upwards [M.order.eventually_ge_atTop (|A| + 1 - b), M.wide.eventually_ge_atTop b] with m l l'
  filter_upwards [d.eventually_near one_pos, (Grid.tendsto_ε.comp M.thin).eventually_lt_const one_pos] with γ h h'
  have e : (M.spot (n, m, γ) j).width a = b + (M.pole m).order := add_right_comm ..
  refine ⟨h'.trans_le ?_, ?_, ?_, free (n, m, γ) j⟩ <;> rw [e] <;> linarith [(abs_lt.1 (h n m j)).2, abs_nonneg A, le_abs_self A]

variable {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k U K} {Λ : W.Limit 𝒰 k K} {G : F.Values N}

variable (M N s a k) in
def iso (i j) : ((M.change N s a).piece i j).Iso k (M.stages N s i j) (M.stages N s).sites :=
  ((M.spot i j).exists_iso N k _ (s i j) a Set.subset_union_left (M.axis_subset _) (M.on_pole _)).choose

theorem iso_Φ (h : W.Has X) (i j) : (M.iso N k s a i j).up (M.exactΦ s a X i j) = M.Φ s X i j :=
  (((M.spot i j).exists_iso N k _ (s i j) a Set.subset_union_left (M.axis_subset _) (M.on_pole _)).choose_spec (M.has_spot h i j)).1

theorem iso_Ψ (h : W.Fin X) (i j) : (M.iso N k s a i j).up (M.exactΨ s a X i j) = M.Ψ s a X i j :=
  (((M.spot i j).exists_iso N k _ (s i j) a Set.subset_union_left (M.axis_subset _) (M.on_pole _)).choose_spec (M.has_spot h.1 i j)).2 (h.fin ..)

namespace Realises
variable (R : M.Realises Λ G A) (a : ℝ) {Y : K.Sub ι}

def exact : (M.exact N (M.first A) a).Limit (M.ultra 𝒰) k G.lin := R.limit.change (M.iso N k _ a)

theorem gives_exact : (R.exact a).Gives G.sheaf := R.gives.change _

theorem exact_Φ (t : Λ.To X Y) : (R.exact a).To (M.exactΦ (M.first A) a X) (G.Φ Y) :=
  have h i j : (M.exactSpot (M.first A) a i j).Has (X i.1 j) := (M.has_spot t.has i j).narrow
  ⟨⟨fun i j => ⟨Spot.sh_values fun _ => h i j, Spot.pow_Φ_lo.trans_le (Spot.Φ_mono (Spot.has_bot _) (h i j) (h i j).bot_le),
      (Spot.Φ_mono (h i j) (Spot.has_top _) (h i j).le_top).trans Spot.pow_Φ_hi.ge⟩,
    fun i j => Spot.on_values (fun _ => h i j) Set.subset_union_left (M.axis_subset _) (M.on_pole _)⟩, (R.to_Φ t).of_eq fun i j => (iso_Φ t.has i j).symm⟩

variable {a}

theorem exact_of_to (f : W.Fin X) {E} (t : R.limit.To (M.Ψ (M.first A) a X) E) : (R.exact a).To (M.exactΨ (M.first A) a X) E := by
  have h i j : (M.exactSpot (M.first A) a i j).Has (X i.1 j) := (M.has_spot f.1 i j).narrow
  refine ⟨?_, t.of_eq fun i j => (iso_Ψ f i j).symm⟩
  simpa only [Piece.top, Piece.bot, Spot.pow_Φ_hi, Spot.pow_Φ_lo] using! (M.exact N (M.first A) a).has_induced (fun i j => (h i j).sh_H (f.fin ..) a)
    fun i j => (h i j).on_H Set.subset_union_left (M.axis_subset _) (M.on_pole _)

theorem exact_Ψ (t : Λ.To X Y) (f : W.Fin X) (b : W.Best 𝒰 X M.x) (l : a ≤ A) : (R.exact a).To (M.exactΨ (M.first A) a X) (G.Ψ a Y) :=
  R.exact_of_to f (R.to_Ψ t f b l)

theorem exact_T (l : a ≤ A) : (R.exact a).To (M.exactΨ (M.first A) a W.top) ((G.T a).pow ι) := R.exact_of_to W.fin_top (R.to_T l)

end Realises
end Master
end GaussianFoundations.Points.Construction.Flat
