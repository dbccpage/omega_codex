import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {A : K.Sub ι} {M N : K.Mod ι} {t : ℝ}

theorem relImage_inf_source {L : Lin} (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) : R.relImage (X ⊓ R.map .fst) = R.relImage X := by
  ext; simp only [mem_relImage, Lin.Sub.mem_inf, mem_map_fst]; grind

theorem relImage_sup_of_le_kernel {L : Lin} {R : L.Sub (ι ⊕ κ)} (X : L.Sub ι) {Y : L.Sub ι} (l : Y ≤ R.comap .inl) : R.relImage (X ⊔ Y) = R.relImage X := by
  refine le_antisymm (fun z m => ?_) (relImage_mono le_rfl le_sup_left)
  obtain ⟨_, m, r⟩ := mem_relImage.1 m
  obtain ⟨x, a, y, b, rfl⟩ := Lin.Sub.mem_sup.1 m
  exact mem_relImage.2 ⟨x, a, by simpa using r.sub (mem_comap_inl.1 (l b))⟩

theorem relImage_lat_source (R : K.Sub (ι ⊕ κ)) : (sub R).relImage (lat (R.map .fst)) = (sub R).relImage (ball 0) := by
  rw [lat, inf_comm, Hom.map_map, relImage_inf_source]

theorem exists_graphIso_relImage (S : K.Sub (κ ⊕ ι)) : ∃ (R : K.Sub (κ ⊕ ι)) (E : K.Sub κ),
    GraphIso R ⊥ E (S.comap .inr) (S.map .snd) ∧ (sub R).relImage (ball 0) = (sub S).relImage (ball 0) := by
  obtain ⟨E, e, d⟩ := exists_integral_compl (GraphIso.le (R := S) ⟨rfl, rfl, rfl, rfl⟩)
  have k {L : Lin} (S : L.Sub (κ ⊕ ι)) (E X : L.Sub κ) : (S ⊓ E.comap .fst).relImage X = S.relImage (E ⊓ X) := by ext; simp; grind
  refine ⟨S ⊓ E.comap .fst, E, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [map_inf_comap, ← e]
  · rw [← (disjoint_of_red d).eq_bot]; ext; simp
  · rw [← relImage_top, ← relImage_top, k, ← relImage_inf_source S ⊤, ← e, sup_comm, top_inf_eq, inf_top_eq, relImage_sup_of_le_kernel _ le_rfl]
  · simp [← relImage_bot, k]
  · rw [← relImage_lat_source S, ← e, lat_sup (red_sup_of_disjoint d), sup_comm, relImage_sup_of_le_kernel _ ((lat_le_sub _).trans_eq (by simp))]
    simp [k, lat]

theorem sub_le_relImage_ball (S : K.Sub (κ ⊕ ι)) : sub A ≤ (sub S).relImage (ball 0) ↔ A ≤ S.relImage ⊥ := by
  refine ⟨fun h => ?_, fun h => (sub.mono h).trans (by rw [Hom.map_relImage]; gcongr; simp)⟩
  obtain ⟨R, E, i, e⟩ := exists_graphIso_relImage S
  have z : R.relPreimage A = ⊥ := (sub_le_ball_iff (t := 0)).1 <| by
    rw [Hom.map_relPreimage]; grw [h, ← e, (i.hom sub).relPreimage_relImage]; simp
  have l : A ≤ S.map .snd := by simpa [relImage_top] using span.mono h
  simpa [z, i.relImage_kernel, l, relImage_bot S] using i.relImage_relPreimage A

theorem exists_core (M : K.Mod ι) : ∃ C, ∀ A, A ≤ C ↔ sub A ≤ M := by
  obtain ⟨R, rfl⟩ := exists_image M
  exact ⟨_, fun _ => (sub_le_relImage_ball R).symm⟩

def core : Hom (Data.lin K) K :=
  have h {ι : Type} [Finite ι] (M : K.Mod ι) := (exists_core M).choose_spec
  .mk' (fun M => (exists_core M).choose) (fun M N => eq_of_forall_le_iff fun A => by rw [le_inf_iff, h, h, h, le_inf_iff])
    (fun f M => by
      have k {ι κ : Type} [Finite ι] [Finite κ] {M : K.Mod ι} (R : K.Sub (κ ⊕ ι)) (e : (sub R).relImage (ball 0) = M) :
        (exists_core M).choose = R.relImage ⊥ := eq_of_forall_le_iff fun A => by rw [h, ← e, sub_le_relImage_ball]
      obtain ⟨R, e⟩ := exists_image M
      rw [k R e, k ((relOfMat f).relComp R) (by simp [e])]; simp)
    fun f M => eq_of_forall_le_iff fun A => by rw [← map_le_iff, h, h, ← map_le_iff, Hom.map_map]

theorem le_core_iff : A ≤ core M ↔ sub A ≤ M := (exists_core M).choose_spec A
@[simp] theorem sub_core_le (M : K.Mod ι) : sub (core M) ≤ M := le_core_iff.1 le_rfl
@[simp] theorem core_le_span (M : K.Mod ι) : core M ≤ span M := by simpa only [span_sub] using span.mono (sub_core_le M)
@[simp] theorem core_sub (A : K.Sub ι) : core (sub A) = A := eq_of_forall_le_iff (by simp [le_core_iff])
@[simp] theorem core_twist (t : ℝ) (M : K.Mod ι) : core (twist t M) = core M := eq_of_forall_le_iff (by simp [le_core_iff])
@[simp] theorem core_ball (t : ℝ) : core (ball t : K.Mod ι) = ⊥ := sub_le_ball_iff.1 (sub_core_le _)
@[simp] theorem core_lat (A : K.Sub ι) : core (lat A) = ⊥ := by simp [lat]
@[simp] theorem core_move (g) (M : K.Mod ι) : core (move g M) = perm g (core M) := by obtain ⟨R, rfl⟩ := exists_image M; simp
theorem Within.core_le : M ≲ N → core M ≤ core N := fun ⟨_, h⟩ => by simpa using core.mono h
theorem core_eq_bot (w : M ≲ ball 0 := by within) : core M = ⊥ := by simpa using w.core_le
protected theorem Lies.core {S} : Lies S M → On S (core M) := fun ⟨T, l, c, h⟩ => ⟨T, l, c, fun g f => by rw [← core_move, h g f]⟩
theorem red_core_le_lead (t : ℝ) (M : K.Mod ι) : red (core M) ≤ lead t M := (lead_sub t _).ge.trans (lead_mono le_rfl (sub_core_le M))

def freeRk (M : K.Mod ι) : ℝ := rk (span M) - rk (core M)

@[simp] theorem freeRk_nonneg (M : K.Mod ι) : 0 ≤ freeRk M := sub_nonneg.2 (rk_mono (core_le_span M))
theorem freeRk_le (M : K.Mod ι) : freeRk M ≤ rk (span M) := by simp [freeRk]
theorem freeRk_eq (M : K.Mod ι) (w : M ≲ ball 0 := by within) : freeRk M = rk (span M) := by simp [freeRk, core_eq_bot w]
@[simp] theorem freeRk_twist (t : ℝ) (M : K.Mod ι) : freeRk (twist t M) = freeRk M := by simp [freeRk]
@[simp] theorem freeRk_move (g) (M : K.Mod ι) : freeRk (move g M) = freeRk M := by simp [freeRk]
@[simp] theorem freeRk_sub (A : K.Sub ι) : freeRk (sub A) = 0 := by simp [freeRk]
@[simp] theorem freeRk_lat (A : K.Sub ι) : freeRk (lat A) = rk A := by simp [freeRk]
@[simp] theorem freeRk_ball (t : ℝ) : freeRk (ball t : K.Mod ι) = Nat.card ι := by simp [freeRk]
@[simp] theorem freeRk_prod (M : K.Mod ι) (N : K.Mod κ) : freeRk (M.prod N) = freeRk M + freeRk N := by simp [freeRk]; ring

theorem freeRk_sup_sub (M : K.Mod ι) (A : K.Sub ι) (w : M ≲ ball 0 := by within) : freeRk (M ⊔ sub A) = exc (span M) A := by
  simp [freeRk, core_eq_bot w, exc]

theorem freeRk_sup_add_inf (M N : K.Mod ι) : freeRk (M ⊔ N) + freeRk (M ⊓ N) = freeRk M + freeRk N := by
  simp only [freeRk, Hom.map_sup, Hom.map_inf]; linarith [rk_sup_add_inf (span M) (span N), rk_sup_add_inf (core M) (core N)]

theorem freeRk_exact (f : Mat ι κ) (M : K.Mod ι) : freeRk (M ⊓ Lin.Sub.ker f) + freeRk (M.map f) = freeRk M := by
  simp only [freeRk, Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_bot]; linarith [rk_exact f (span M), rk_exact f (core M)]

section
variable {R : K.Mod (ι ⊕ κ)} {E' E : K.Mod ι} {F' F : K.Mod κ} (i : GraphIso R E' E F' F)
include i

theorem _root_.Maass.GraphIso.len_relImage' (M N : K.Mod ι) (w : M ⊓ E ≲ N ⊔ E' := by within) :
    len (R.relImage M) (R.relImage N) = len (M ⊓ E) (N ⊔ E') := by
  have a : R.relImage (M ⊓ E) = R.relImage M := i.source ▸ relImage_inf_source R M
  have b := relImage_sup_of_le_kernel N i.kernel.ge
  refine le_antisymm (a ▸ b ▸ len_relImage_le R _ _ w) (le_of_eq_of_le ?_ (len_relPreimage_le R _ _ (a ▸ b ▸ Within.rfl.relImage w)))
  rw [i.relPreimage_relImage, i.relPreimage_relImage, len_sup_of_le le_sup_right, sup_comm (N ⊓ E), ← sup_inf_assoc_of_le _ i.le,
    len_inf_of_le inf_le_right, sup_comm]

theorem _root_.Maass.GraphIso.len_relImage (l : M ≤ E) (l' : E' ≤ N) (w : M ≲ N := by within) : len (R.relImage M) (R.relImage N) = len M N := by
  rw [i.len_relImage' M N, inf_eq_left.2 l, sup_eq_left.2 l']

end

theorem _root_.Maass.GraphIso.relComp {L : Lin} {R : L.Sub (ι ⊕ κ)} {S : L.Sub (κ ⊕ μ)} {E' E F' F G' G} (j : GraphIso S F' F G' G)
    (i : GraphIso R E' E F' F) : GraphIso (S.relComp R) E' E G' G where
  source := by rw [← relPreimage_top, relPreimage_relComp, relPreimage_top, j.source, ← relImage_relSymm, i.symm.relImage_source]
  kernel := by rw [← relPreimage_bot, relPreimage_relComp, relPreimage_bot, j.kernel, ← relImage_relSymm, i.symm.relImage_kernel]
  target := by rw [← relImage_top, relImage_relComp, relImage_top, i.target, j.relImage_source]
  slack := by rw [← relImage_bot, relImage_relComp, relImage_bot, i.slack, j.relImage_kernel]

theorem relImage_ball_of_red {R : K.Sub (κ ⊕ ι)} (h : (red R).map .snd = red (R.map .snd)) : (sub R).relImage (ball 0) ⊓ ball 0 = lat (R.map .snd) := by
  rw [lat_map h.symm, lat, ← ball_prod]; ext; simp only [Lin.Sub.mem_inf, mem_relImage, mem_map_snd, rel_inf, rel_prod]; grind

theorem relImage_ball_of_graphIso {R : K.Sub (κ ⊕ ι)} {E} (i : GraphIso R ⊥ E ⊥ A) (j : GraphIso (red R) ⊥ (red E) ⊥ (red A)) :
    (sub R).relImage (ball 0) = lat A := by
  have a := relImage_ball_of_red (R := R) (by rw [i.target, j.target])
  have b := relImage_ball_of_red (R := R.relSymm) (by rw [i.symm.target, red.toSpec.map_relSymm, j.symm.target])
  rw [i.target] at a; rw [i.symm.target] at b
  refine le_antisymm ?_ (a.ge.trans inf_le_left)
  grw [← relImage_lat_source, i.source, ← b, inf_le_left]
  simp [(i.hom sub).relImage_relPreimage, lat]

theorem exists_integral_iso {E : K.Sub κ} (r : rk E = rk A) :
    ∃ R, GraphIso R ⊥ E ⊥ A ∧ GraphIso (red R) ⊥ (red E) ⊥ (red A) ∧ (sub R).relImage (ball 0) = lat A := by
  obtain ⟨S, -, j⟩ := (rich_top (Ω := K.Res)).exists_graphIso (E := red E) (F := red A) trivial trivial trivial trivial bot_le bot_le (by simpa)
  obtain ⟨R, rfl, i⟩ := exists_lift_graphIso j
  exact ⟨R, i, j, relImage_ball_of_graphIso i j⟩

end RankTwoForms.ValuedField
