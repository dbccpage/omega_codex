import Gln.GaussianModel.Foundations.Lines.Closure.Lemmas
import Gln.GaussianModel.Foundations.Lines.Closure.FiniteParts

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Filter Topology Lines.Closure
open Lines (Ind Space Flags)
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {A A' : Flags Ω} [A.IsLine] [A'.IsLine] {D : ℝ → (A.space.tens A.space).Sub}

variable (A) in
theorem covers_deg (c) : ∀ᶠ F in atTop, Covers (A.deg c) (incl F) := eventually_covers (Flags.IsLine.tripod.isSpace c)

structure IsPoint (D : ℝ → (A.space.tens A.space).Sub) (j : SitedFieldEmbedding Ω Ω') (Z : ℝ → ∀ F : Finset A.space.I, Ω'.Sub F) : Prop where
  splits (c F) : Covers (A.deg c) (incl F) → Splits (j (part ⊥ (incl F))) (j (part (A.deg c) (incl F))) (j (part ⊤ (incl F))) (Z c F)
  mono {c c' F F'} (l : F ⊆ F') : c' ≤ c → Covers (A.deg c) (incl F) → Covers (A.deg c') (incl F') → Z c F ≤ (Z c' F').comap (into l)
  box {u v F} : Covers (A.deg u) (incl F) → Covers (A.deg v) (incl F) → j (part₂ (D (u + v)) (incl F) (incl F)) ≤ either (fst (Z u F)) (snd (Z v F))

theorem IsPoint.exists_self {Z} (h : IsPoint D (.id Ω) Z) (g : A.IsGraph A D) :
    ∃ z : A.Point, ∀ c F, Covers (A.deg c) (incl F) → part (z.step c) (incl F) = Z c F := by
  have t : A.IsTripod := Flags.IsLine.tripod
  choose z k e using fun c => exists_isCompl (t.isSpace c) (Z c) (h.splits c) fun _ _ l => h.mono l le_rfl
  refine ⟨⟨z, ⟨fun u v l => le_of_parts ?_, fun {c} l => by simpa [deg_eq_bot l] using (k c).sup_eq_top⟩, fun {c} _ => ?_, fun g' u v => ?_⟩, e⟩
  · filter_upwards [covers_deg A u, covers_deg A v] with F a b
    rw [part_into (z u) subset_rfl, e u F a, e v F b]; exact h.mono _ l b a
  · rw [Space.Sub.corank_eq, ← (k c).sup_eq_top, Space.Sub.isExcess.sup_left, ← Space.Sub.isExcess.inf_right, (k c).inf_eq_bot]; exact rank_deg A c
  · obtain rfl := g.unique t t g'
    refine le_of_parts₂ ?_
    filter_upwards [covers_deg A u, covers_deg A v] with F a b
    rw [part₂_box, e u F a, e v F b]; exact le_inf (h.box a b) (part₂_le ..)

theorem IsPoint.exists {j : SitedFieldEmbedding Ω Ω'} {Z} (h : IsPoint D j Z) (g : A.IsGraph A D) :
    ∃ z : (A.map j).Point, ∀ c (F : Finset A.space.I), Covers (A.deg c) (incl F) → part (ι := F) (z.step c) (incl F) = Z c F := by
  have cov {c F} := covers_map (X := A.deg c) (f := incl F) j
  suffices k : IsPoint (A := A.map j) (fun c => Space.Sub.map₂ j (D c)) (.id Ω') Z from
    (k.exists_self ((Flags.isGraph_map j).2 g)).imp fun z e c F a => e c F (cov.2 a)
  refine ⟨fun c (F : Finset A.space.I) a => ?_, fun l m a b => h.mono l m (cov.1 a) (cov.1 b), fun {u v} {F : Finset A.space.I} a b =>
    (part₂_map j (D (u + v)) (incl F) (incl F)).trans_le (h.box (cov.1 a) (cov.1 b))⟩
  have := h.splits c F (cov.1 a)
  simp only [← part_map, Space.Sub.map_top, Space.Sub.map_bot] at this; exact this

section
variable (Λ : Ultra (hyperfilter ℕ) (fun _ => Ω) Ω') [Λ.Termwise] {ι κ : Type} [Finite ι] [Finite κ]

omit [Complete Ω] [Complete Ω'] in
theorem lim_either (X : ℕ → Ω.Sub ι) (Y : ℕ → Ω.Sub κ) : Λ.lim (fun n => either (fst (X n)) (snd (Y n))) = either (fst (Λ.lim X)) (snd (Λ.lim Y)) := by
  have key {σ} {s : Emb Ω Ω} {t : Emb Ω' Ω'} (h : IsShift σ s) (k : IsShift σ t) {ι : Type} [Finite ι] (X : ℕ → Ω.Sub ι) :
      Λ.lim (fun n => s (X n)) = t (Λ.lim X) := by
    obtain ⟨S, c, o⟩ := exists_on_family X
    obtain ⟨g, e⟩ := Site.exists_extend c h.injective.injOn
    simp [h.eq (o _) e, k.eq (Λ.on_lim trivial (.of_forall o)) e]
  simp [either, key isShift_fst isShift_fst, key isShift_snd isShift_snd]

theorem exists_limPoint (a : ℕ → A.Point) : ∃ z : (A.map ⟨Λ.diag, Λ.diag_perm⟩).Point, ∀ c (F : Finset A.space.I),
    part (ι := F) (z.step c) (incl F) = Λ.lim fun n => part ((a n).step c) (incl F) := by
  obtain ⟨D, g, -⟩ := Flags.IsLine.diagonal (A := A)
  have : IsPoint D ⟨Λ.diag, Λ.diag_perm⟩ fun c F => Λ.lim fun n => part ((a n).step c) (incl F) := by
    refine ⟨fun c F h => ?_, fun l m _ _ => ?_, fun {u v F} _ _ => ?_⟩
    · have s (n) := h.splits (isCompl_step (a n) c)
      exact ⟨(Λ.lim_inf trivial trivial).symm.trans (congrArg _ (funext fun n => (s n).inf)),
        (Λ.lim_sup trivial trivial).symm.trans (congrArg _ (funext fun n => (s n).sup))⟩
    · exact (Λ.lim_mono (.of_forall fun n => (part_mono ((a n).flag.anti m) _).trans (part_into _ l).le)).trans (Λ.lim_comap _ trivial).le
    · exact (Λ.lim_mono (.of_forall fun n => (part₂_mono ((a n).box g u v) ..).trans ((part₂_box ..).trans_le inf_le_left))).trans (lim_either ..).le
  refine (this.exists g).imp fun z e c F => ?_
  obtain ⟨F', h, l⟩ := ((covers_deg A c).and (eventually_ge_atTop F)).exists
  exact (part_into (z.step c) l).trans ((congrArg (Lin.Sub.comap (into l)) (e c F' h)).trans
    ((Λ.lim_comap _ trivial).symm.trans (congrArg _ (funext fun n => (part_into _ l).symm))))

end

theorem exists_tendsto (a : ℕ → A.Point) (b : ℕ → A'.Point) : ∃ (E : Ext Ω) (y : (A.map E.j).Point) (z : (A'.map E.j).Point),
    ∀ {Y w} u v, Y ≤ (A.deg w).tens (A'.deg w) → Tendsto (fun n => Y.excess (box ((a n).step u) ((b n).step v))) (hyperfilter ℕ)
      (𝓝 ((Space.Sub.map₂ E.j Y).excess (box (y.step u) (z.step v)))) := by
  obtain ⟨N, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) fun _ => Ω
  have := Λ.complete
  let j : SitedFieldEmbedding Ω N := ⟨Λ.diag, Λ.diag_perm⟩
  obtain ⟨y, p⟩ := exists_limPoint Λ a; obtain ⟨z, q⟩ := exists_limPoint Λ b
  refine ⟨⟨N, j⟩, y, z, fun {Y w} u v l => ?_⟩
  obtain ⟨F, h⟩ := (covers_deg A w).exists; obtain ⟨G, k⟩ := (covers_deg A' w).exists
  have := ENNReal.tendsto_ofReal (Λ.tendsto_excess₂ (fun _ => part₂ Y (incl F) (incl G))
    fun n => either (fst (part ((a n).step u) (incl F))) (snd (part ((b n).step v) (incl G))))
  rw [lim_either, ← p, ← q] at this
  rw [h.excess_map k l]; exact this.congr fun n => (h.excess_box k l ..).symm

end GaussianFoundations.NewPoints
