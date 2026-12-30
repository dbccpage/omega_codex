import Gln.GaussianModel.SteinbergRankThree.Surface.Jets.Multiplicativity
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {U : Level G} {ε : ℝ}

def fresh : Filter (Frame Ω G P) where
  sets := {s | ∃ R : Set Site, R.Countable ∧ ∃ w, ∀ T ∈ v.frames, Disjoint T.sites R → w ≤ T.width → T ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset := fun ⟨R, c, w, h⟩ l => ⟨R, c, w, fun T m d k => l (h T m d k)⟩
  inter_sets := fun ⟨R, c, w, h⟩ ⟨R', c', w', h'⟩ => ⟨R ∪ R', c.union c', max w w', by simp +contextual [h, h']⟩

instance fresh_neBot : v.fresh.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, c, w, h⟩ =>
  let ⟨T, m, e, d⟩ := v.exists_frame_off c (lt_max_of_lt_right (b := w) one_pos)
  ⟨T, h T m d (e ▸ le_max_left ..)⟩

section
omit [IsRich Ω]

theorem fresh_mem : ∀ᶠ T in v.fresh, T ∈ v.frames := ⟨∅, by simp, 0, fun _ m _ _ => m⟩

theorem fresh_disjoint {R : Set Site} (c : R.Countable) : ∀ᶠ T in v.fresh, Disjoint T.sites R := ⟨R, c, 0, fun _ _ d _ => d⟩

theorem fresh_wide (w : ℝ) : ∀ᶠ T in v.fresh, w ≤ T.width := ⟨∅, by simp, w, fun _ _ _ l => l⟩

theorem fresh_fits (s : tsupport E ⊆ S.nhd) : ∀ᶠ T in v.fresh, S.Fits T E := (v.fresh_mem.and (v.fresh_wide _)).mono fun _ h => ⟨v.subset h.1, s, h.2⟩

theorem fresh_off (A : Ω.Sub ι) : ∀ᶠ T in v.fresh, On T.sitesᶜ A :=
  let ⟨_, _, c, o⟩ := On.exists_countable (on_univ A)
  (v.fresh_disjoint c).mono fun _ => On.compl o

theorem fresh_dom (a : v.field A) : ∀ᶠ T in v.fresh, v.dom T A := (v.fresh_off A).mono fun _ o => ⟨a, o⟩

end

def VanishesIn (T : Frame Ω G P) (E : Profile G) (Y A : Ω.Sub ι) : Prop :=
  ∀ C D, S.Fits T D → D ≤ C + E → Y ⊓ (T.K v.pt C).pow ι ≤ v.jets T D A

structure Vanishes (E : Profile G) (Y A : Ω.Sub ι) : Prop where
  field : v.field A
  eventually : ∀ᶠ T in v.fresh, v.VanishesIn T E Y A

theorem vanishes_zero (a : v.field A) : v.Vanishes 0 Y A :=
  ⟨a, .of_forall fun T _ _ _ l => inf_le_right.trans ((Lin.Sub.pow_mono (T.K_anti _ (by simpa using l))).trans (v.K_le_jets ..))⟩

theorem vanishes_of_le (c : v.const Y) (a : v.field A) (l : Y ≤ A) : v.Vanishes E Y A := by
  refine ⟨a, ?_⟩
  filter_upwards [v.fresh_mem, v.fresh_off Y, v.fresh_dom a] with T m y a C D e _
  grw [← v.jets_mono m e (v.dom_const c y) a l, v.jets_const m e c y, T.K_le]
  exact le_sup_right

variable {v}

theorem VanishesIn.comap (h : v.VanishesIn T E Y A) (m : T ∈ v.frames) (a : v.dom T A) (f : Mat κ ι) :
    v.VanishesIn T E (Y.comap f) (A.comap f) := fun C D e l => by
  grw [v.jets_comap m e a, ← h C D e l, comap_inf_pow]
  exact inf_le_inf_left _ (T.K_pow_le ..)

namespace Vanishes

theorem mono (h : v.Vanishes E Y A) (e : E' ≤ E) (y : X ≤ Y) (l : A ≤ B) (b : v.field B) : v.Vanishes E' X B := by
  refine ⟨b, ?_⟩
  filter_upwards [v.fresh_mem, h.2, v.fresh_dom h.1, v.fresh_dom b] with T m h a b C D f k
  grw [y, h C D f (by grw [k, e]), v.jets_mono m f a b l]

theorem sup (h : v.Vanishes E X A) (k : v.Vanishes E Y A) : v.Vanishes E (X ⊔ Y) A := by
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2, k.2, v.fresh_off X, v.fresh_off Y] with T h k x y C D e l
  rw [sup_inf_pow (Frame.off_indep_K _ _ x) (Frame.off_indep_K _ _ y)]
  exact sup_le (h C D e l) (k C D e l)

theorem inf (h : v.Vanishes E X A) (k : v.Vanishes E Y B) : v.Vanishes E (X ⊓ Y) (A ⊓ B) := by
  refine ⟨Class.inf _ h.1 k.1, ?_⟩
  filter_upwards [v.fresh_mem, h.2, k.2, v.fresh_dom h.1, v.fresh_dom k.1] with T m h k a b C D e l
  rw [v.jets_inf m e a b, inf_inf_distrib_right]
  exact inf_le_inf (h C D e l) (k C D e l)

theorem map (h : v.Vanishes E Y A) (f : Mat ι κ) : v.Vanishes E (Y.map f) (A.map f) := by
  refine ⟨Class.map _ h.1, ?_⟩
  filter_upwards [v.fresh_mem, h.2, v.fresh_dom h.1, v.fresh_off Y] with T m h a y C D e l
  grw [v.jets_map m e a, ← map_inf_pow (Frame.off_indep_K _ _ y), h C D e l]
  exact le_sup_left

theorem comap (h : v.Vanishes E Y A) (f : Mat κ ι) : v.Vanishes E (Y.comap f) (A.comap f) :=
  ⟨Class.comap _ h.1, by filter_upwards [v.fresh_mem, h.2, v.fresh_dom h.1] with T m h a using h.comap m a f⟩

end Vanishes
end SteinbergRankThree.Surface.Var
