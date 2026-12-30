import Gln.Motives.AbelianVarieties.Shtukas.Noise.Basic
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Function Fibre

variable {I : Index} {S : I → System} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
  {Y Z K : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}

def Under (φ : Fibre I S) (Y Z : ∀ i, (S i).Flag (X i)) (f : ∀ i, X i →+ X' i) : Prop :=
  φ.rk (fun i => (S i).oplus (Y i) (Z i)) (fun i => ((f i).comp (.fst _ _)).prod ((AddMonoidHom.id (X i)).coprod (.id _))) ≤
    φ.rk Y f + φ.rk Z fun i => .id (X i)

variable [NoisesExist] [StateTheory]

omit [StateTheory] in
theorem prod_eq_zero {φ : Fibre I S} (z : φ.E fun i => X i × X' i) :
    z = 0 ↔ φ.hom (fun i => .fst (X i) (X' i)) z = 0 ∧ φ.hom (fun i => .snd (X i) (X' i)) z = 0 :=
  ⟨fun h => by simp [h], fun h => by simpa [h] using hom_coprod (fun i => .inl (X i) (X' i)) (fun i => .inr _ _) z⟩

theorem under_iff {φ : Fibre I S} (h : φ.State Y) (k : φ.State Z) :
    Under φ Y Z f ↔ φ.N Y ⊓ (φ.hom f).ker ≤ φ.N Z := by
  unfold Under
  set G := fun i => ((f i).comp (.fst _ (X i))).prod ((AddMonoidHom.id (X i)).coprod (.id _))
  have ker (z) : φ.hom G z = 0 ↔ φ.hom f (φ.hom (fun i => .fst (X i) (X i)) z) = 0 ∧
      φ.hom (fun i => .snd (X i) (X i)) z = -φ.hom (fun i => .fst (X i) (X i)) z := by
    rw [prod_eq_zero, hom_hom, hom_hom, hom_hom]
    simp only [G, AddMonoidHom.fst_comp_prod, AddMonoidHom.snd_comp_prod, hom_coprod, hom_id, add_eq_zero_iff_eq_neg']
  have d := (h.oplus k).def_N
  have e : ((φ.N fun i => (S i).oplus (Y i) (Z i)) ⊓ (φ.hom G).ker).map (φ.hom fun i => .fst (X i) (X i)) =
      φ.N Y ⊓ (φ.hom f).ker ⊓ φ.N Z := by
    ext y
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, ker, h.mem_oplus k]
    refine ⟨?_, fun m => ⟨both y (-y), by simp [m]⟩⟩
    rintro ⟨z, ⟨⟨a, b⟩, c, e⟩, rfl⟩
    exact ⟨⟨a, c⟩, by simpa [e] using b⟩
  have a := ((d.inf_ker G).dim_map_eq_iff fun i => .fst (X i) (X i)).2 fun z m e =>
    (prod_eq_zero z).2 ⟨e, by simpa [e] using ((ker z).1 m.2).2⟩
  rw [e] at a
  have b : dim (φ.N fun i => (S i).oplus (Y i) (Z i)) = dim (φ.N Y) + dim (φ.N Z) := by
    rw [h.dim_N, k.dim_N, (h.oplus k).dim_N, ← h.rk_prodMap k]; rfl
  rw [(h.def_N.inf_ker f).le_iff k.def_N, (h.def_N.inf_ker f).excess_eq k.def_N, ← (h.oplus k).dim_map_N,
    ← h.dim_map_N, ← k.dim_N]
  constructor <;> intro <;> linarith [d.dim_map G, h.def_N.dim_map f]

abbrev raise (Y : ∀ i, (S i).Flag (X i)) : ∀ i, (S i).Flag (X i) := fun i => (Y i + ((S i).whole (X i) (-1)))

variable {ex : ∀ i, (S i).Exact} [∀ i, Finite (X i)] [∀ i, Finite (X' i)] [TameFlagLaws]
set_option linter.unusedSectionVars false

local notation "φ" => Fibre.self I S ex

theorem state_add (h : (φ).State Y) (k : (φ).State Z) : (φ).State fun i => (Y i + Z i) :=
  h.sum k (isSum_self ex _ _) (h.tame.tame_add₃ k.tame)

theorem state_raise (h : (φ).State Y) : (φ).State (raise Y) := state_add h (state_whole h.sample zero_le_one)

theorem rk_raise {X' : I → Type} [∀ i, AddCommGroup (X' i)] (h : (φ).State Y) (f : ∀ i, X i →+ X' i) :
    (φ).rk (raise Y) f = (φ).rk Y f + (φ).rk (fun i => (S i).whole (X i) (-1)) f := by
  rw [h.rk_sum_whole (isSum_self ex _ _), rk_whole h.sample]

include ex in
theorem oplus_raise : (fun i => (S i).oplus (raise Y i) (raise Y' i)) = raise fun i => (S i).oplus (Y i) (Y' i) :=
  funext fun i => by rw [← (S i).oplus_add_oplus₃ _ _ _ _ (ex i), System.oplus_whole]

theorem N_add_le_N_raise (h : (φ).State Y) (k : (φ).State K) (m : (φ).Mor K (fun i => (S i).whole (X i) (-1)) fun _ => .id _) :
    (φ).N (fun i => (Y i + K i)) ≤ (φ).N (raise Y) :=
  ((state_add h k).N_le_iff (state_raise h)).2
    (h.self.sum m h h k (state_whole h.sample zero_le_one) (isSum_self ex _ _) (isSum_self ex _ _))

theorem whole_le_raise (h : (φ).State Y) : (φ).N (fun i => (S i).whole (X i) (-1)) ≤ (φ).N (raise Y) := by
  have w : (φ).State _ := state_whole h.sample zero_le_one
  refine (w.N_le_iff (state_raise h)).2 ?_
  simpa using h.zero.sum w.self (state_zero h.sample) h w w (isSum_self ex _ _) (isSum_self ex _ _)

theorem hom_mem_whole (h : I.Sample X) (h' : I.Sample X') (f : ∀ i, X i →+ X' i) {x}
    (m : x ∈ (φ).N fun i => (S i).whole (X i) (-1)) : (φ).hom f x ∈ (φ).N fun i => (S i).whole (X' i) (-1) :=
  ((state_whole h zero_le_one).mor_iff (state_whole h' zero_le_one)).1 (whole_mor le_rfl f) x m

theorem Under.raise (u : Under φ Y Z f) (h : (φ).State Y) (k : (φ).State Z) : Under φ (raise Y) (raise Z) f := by
  have w : (φ).State _ := state_whole h.sample zero_le_one
  have := (under_iff (f := f) w w).2 inf_le_left
  simp only [Under, System.oplus_whole] at this u
  rw [Under, oplus_raise (ex := ex), rk_raise (h.oplus k), rk_raise h, rk_raise k]
  linarith

theorem Under.mor (u : Under φ Y Z f) (h : (φ).State Y) (k : (φ).State Z) (hK : (φ).State K)
    (mY : (φ).Mor Y (fun i => (S i).whole (X i) (-1)) fun _ => .id _)
    (mK : (φ).Mor K (fun i => (S i).whole (X i) (-1)) fun _ => .id _) (kill : (φ).Mor K (fun _ => 0) f)
    (s : ∀ i, X' i →+ X i) (hs : ∀ i y, f i (s i y) = y) :
    (φ).Mor (fun i => (Y i + K i)) (Lang.raise Z) fun _ => .id _ := by
  have sX' := h.sample.of_surjective (fun i => f i) fun i y => ⟨_, hs i y⟩
  have w' : (φ).State _ := state_whole sX' zero_le_one
  have m : (φ).Mor (fun i => (Y i + K i)) (fun i => (S i).whole (X' i) (-1)) f := by
    simpa using ((whole_mor le_rfl f).comp mY h (state_whole h.sample zero_le_one) w').sum kill h w' hK (state_zero sX')
      (isSum_self ex _ _) (isSum_self ex _ _)
  refine ((state_add h hK).N_le_iff (state_raise k)).1 fun y hy => ?_
  have m₀ := hom_mem_whole sX' h.sample s (((state_add h hK).mor_iff w').1 m y hy)
  have := (under_iff (state_raise h) (state_raise k)).1 (u.raise h k) (AddSubgroup.mem_inf.2
    ⟨sub_mem (N_add_le_N_raise h hK mK hy) (whole_le_raise h m₀), by
      rw [AddMonoidHom.mem_ker, map_sub, hom_hom f s, hom_ext (f := fun i => (f i).comp (s i)) (f' := fun _ => .id _) hs,
        hom_id, sub_self]⟩)
  simpa using add_mem this (whole_le_raise k m₀)

theorem mor_of_raise {D} {u : ℝ} (b : (φ).Box Y D) (h' : (φ).State Y') (hu : 0 ≤ u)
    (m : (φ).Mor (fun i => ((u + 1 : ℝ) • Y i)) (raise Y') f) : (φ).Mor (fun i => ((u : ℝ) • Y i)) Y' f := by
  have h := b.toState
  have w : (φ).State _ := state_whole h.sample zero_le_one
  have w' : (φ).State _ := state_whole h'.sample zero_le_one
  have p : 0 ≤ u + 1 := by linarith
  have A := (h.smul p).def_N
  have inj := (A.dim_map_eq_iff fun i => QuotientAddGroup.mk' (D i)).1 (by
    rw [(h.smul p).dim_map_N, (h.smul p).dim_N, h.rk_smul p, h.rk_smul p, b.rk_id, b.rk_quot])
  have le := ((A.inf w.def_N).map fun i => QuotientAddGroup.mk' (D i)).dim_mono (w.def_N.map _) (AddSubgroup.map_mono inf_le_right)
  rw [((A.inf w.def_N).dim_map_eq_iff _).2 fun x m => inj x m.1, w.dim_map_N, rk_whole h.sample] at le
  simp only [QuotientAddGroup.ker_mk', ← b.rk_id] at le
  have eq := (A.sup w.def_N).eq_of_dim_le (state_raise (h.smul hu)).def_N
    (sup_le (by simpa only [GaussianFoundations.Flag.add_smul _ hu zero_le_one, GaussianFoundations.Flag.one_smul] using N_add_le_N_raise (h.smul hu) h b.mor_whole)
      (whole_le_raise (h.smul hu))) (by
    have := HasDim.modular A w.def_N
    rw [(h.smul p).dim_N, w.dim_N, h.rk_smul p] at this
    rw [(state_raise (h.smul hu)).dim_N, rk_raise (h.smul hu), h.rk_smul hu]
    linarith)
  have m' : (φ).Mor (raise fun i => ((u : ℝ) • Y i)) (raise Y') f := by
    refine ((state_raise (h.smul hu)).mor_iff (state_raise h')).2 fun x hx => ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 (eq.ge hx)
    rw [map_add]
    exact add_mem (((h.smul p).mor_iff (state_raise h')).1 m y hy) (whole_le_raise h' (hom_mem_whole h.sample h'.sample f hz))
  rw [(state_raise (h.smul hu)).mor_iff_rk (state_raise h'), oplus_raise (ex := ex), rk_raise ((h.smul hu).oplus h'),
    rk_raise h'] at m'
  have := (w.mor_inr w').rk_le w' (w.oplus w') fun i => (f i).coprod (.id _)
  simp only [AddMonoidHom.coprod_comp_inr, System.oplus_whole] at this
  exact ((h.smul hu).mor_iff_rk h' f).2 (by linarith)

end ShtukaTheory.Lang
