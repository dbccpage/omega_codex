import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Homology.GradedCubes
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Pencil

noncomputable section

namespace SteinbergRankThree.Picard.Homology
open GaussianFoundations Finset Picard.Graded Homology.Cube Lin.Map

variable {ι σ S : Type} [Fintype ι] [Fintype σ] [LinearOrder σ] [CommRing S] {sec : (ι → ℕ) → AddSubgroup S} {W e : ι → ℕ}
  (U : Graded sec W) (d : σ → ι → ℕ) (w : σ → S) (s : Fin 2 → S) (a b c : ι → ℕ) (ε : ℝ)

def lower (r : ℕ) : ℝ := exc ((cube U d w a).below r ⊓ (cube U d w a).cx.cycles) (cube U d w a).cx.bounds

abbrev enter := ((along U d a b (s 0)).pair (along U d a b (s 1))).copy _ (pair_apply _ _)

abbrev leave := ((-along U d b c (s 1)).copair (along U d b c (s 0))).copy _ (copair_apply _ _)

variable (e) in
structure Row : Prop where
  w_mem (i) : w i ∈ sec (d i)
  s_mem (i) : s i ∈ sec e
  ab : a + e = b
  bc : b + e = c
  le : c + ∑ i, d i ≤ W
  inj {a b x : _} : a + e = b → b ≤ W → x ∈ U.top a → U.act a b (s 0) x ∈ U.bot b → x ∈ U.bot a
  mid {a b c y z : _} : a + e = b → b + e = c → c ≤ W → y ∈ U.top b → z ∈ U.top b →
    U.act b c (s 0) z - U.act b c (s 1) y ∈ U.bot c → ∃ x ∈ U.top a, y - U.act a b (s 0) x ∈ U.bot b
  fibre : (cube (U.modulo (U.multiples univ s_mem)) d w c).cx.defect ≤ ε

namespace Row

variable {U d w s a b c ε} (h : Row e U d w s a b c ε)
include h

local notation "K" k:max => Cube.cx (cube U d w k)

theorem le_mid : b + ∑ i, d i ≤ W := le_trans (add_le_add (h.bc ▸ le_self_add) le_rfl) h.le

theorem le_left : a + ∑ i, d i ≤ W := le_trans (add_le_add (h.ab ▸ le_self_add) le_rfl) h.le_mid

theorem leftExact : Cx.LeftExact (K a) (K b).twice (K c) (enter U d s a b) (leave U d s b c) := by
  have f i := isHom_along (U := U) h.w_mem h.ab h.le_mid (h.s_mem i)
  have g i := isHom_along (U := U) h.w_mem h.bc h.le (h.s_mem i)
  have comm {x} (m : x ∈ (K a).top) : along U d b c (s 1) (along U d a b (s 0) x) = along U d b c (s 0) (along U d a b (s 1) x) := chain_ext fun I =>
    act_comm (degree_along h.ab) (degree_along h.bc) (degree_along h.ab) (window h.le) (h.s_mem _) (h.s_mem _) (mem_top.1 m I)
  refine ⟨?_, ?_, fun m => by simp [comm m], fun m k => mem_bot.2 fun I => ?_, fun {y} m k => ?_⟩
  · constructor <;> simp +contextual [(f _).top, (f _).bot, (f _).comm]
  · constructor <;> simp +contextual [(g _).top, (g _).bot, (g _).comm, add_mem]
  · exact h.inj (degree_along h.ab) (window h.le_mid) (mem_top.1 m I) (mem_bot.1 (Lin.Sub.mem_prod.1 k).1 I)
  obtain ⟨m, m'⟩ := Lin.Sub.mem_prod.1 m
  rw [copy_apply, Lin.Map.neg_apply, neg_add_eq_sub] at k
  obtain ⟨x, t, o⟩ : ∃ x ∈ (K a).top, (fun i => y (.inl i)) - along U d a b (s 0) x ∈ (K b).bot := by
    choose x t o using fun I => h.mid (degree_along h.ab) (degree_along h.bc) (window h.le) (mem_top.1 m I) (mem_top.1 m' I) (mem_bot.1 k I)
    exact ⟨chain x, mem_top.2 t, mem_bot.2 o⟩
  have : along U d b c (s 0) ((fun i => y (.inr i)) - along U d a b (s 1) x) ∈ (K c).bot := by simpa [comm t] using add_mem k ((g 1).bot o)
  exact ⟨x, t, Lin.Sub.mem_prod.2 ⟨o, mem_bot.2 fun I =>
    h.inj (degree_along h.bc) (window h.le) (mem_top.1 (sub_mem m' ((f 1).top t)) I) (mem_bot.1 this I)⟩⟩

theorem fibre_bot : (cube (U.modulo (U.multiples univ h.s_mem)) d w c).cx.bot = (leave U d s b c).image (K b).twice.top ⊔ (K c).bot := by
  ext x
  rw [mem_image_sup, mem_bot]
  refine (forall_congr' fun I => mem_multiples (h := h.s_mem) (window h.le) fun _ _ => degree_along h.bc).trans ⟨fun k => ?_, fun ⟨y, t, o⟩ I => ?_⟩
  · choose y t o using k
    exact ⟨Sum.elim (-chain (y · 1)) (chain (y · 0)), Lin.Sub.mem_prod.2 ⟨mem_top.2 fun I => neg_mem (t I 1), mem_top.2 (t · 0)⟩,
      mem_bot.2 fun I => by simpa [cube, add_comm (U.act _ _ (s 1) _), ← Pi.neg_def] using o I⟩
  · obtain ⟨t, t'⟩ := Lin.Sub.mem_prod.1 t
    exact ⟨![term I fun i => y (.inr i), -term I fun i => y (.inl i)], Fin.forall_fin_two.2 ⟨mem_top.1 t' I, neg_mem (mem_top.1 t I)⟩,
      by simpa [cube, add_comm (U.act _ _ (s 0) _)] using mem_bot.1 o I⟩

theorem excess_middle₂ :
    exc ((K b).twice.top ⊓ (leave U d s b c).preimage (K c).bounds) ((enter U d s a b).image (K a).top ⊔ (K b).twice.bounds) ≤ ε :=
  (h.leftExact.excess_middle₂ (good_cube h.w_mem h.le_mid).cx.twice (good_cube h.w_mem h.le).cx h.fibre_bot).trans h.fibre

theorem excess_left_pencil (r) : exc ((enter U d s a b).preimage ((K b).bounds.prod (K b).bounds) ⊓ (cube U d w a).below (r + 1)) (K a).bounds ≤
    lower U d w c r + ε := by
  refine (excess_mono₃ ?_ le_rfl).trans <| (h.leftExact.excess_left₄ (good_cube h.w_mem h.le_left).cx (good_cube h.w_mem h.le_mid).cx.twice
    (C := ((cube U d w b).below r).prod ((cube U d w b).below r)) fun x => by simp +contextual [mem_below]).trans <|
      add_le_add (excess_mono₃ (inf_le_inf_right _ (image_le_iff.2 fun x => ?_)) le_rfl) h.excess_middle₂
  · rintro x ⟨k, m⟩
    obtain ⟨k, k'⟩ := Lin.Sub.mem_prod.1 (Lin.Map.mem_preimage.1 k)
    obtain ⟨y, t, o⟩ := bounds_below k (along_below h.w_mem h.ab h.le_mid (h.s_mem 0) m)
    obtain ⟨z, t', o'⟩ := bounds_below k' (along_below h.w_mem h.ab h.le_mid (h.s_mem 1) m)
    exact ⟨(mem_below.1 m).1, Lin.Map.mem_preimage.2 (mem_image_sup.2 ⟨Sum.elim y z, Lin.Sub.mem_prod.2 ⟨t, t'⟩, Lin.Sub.mem_prod.2 ⟨o, o'⟩⟩)⟩
  · simp +contextual [add_mem, along_below h.w_mem h.bc h.le (h.s_mem _)]

theorem lower_succ (r) : lower U d w a (r + 1) ≤ 2 * lower U d w b (r + 1) + (lower U d w c r + ε) := by
  let Z := (cube U d w b).below (r + 1) ⊓ (K b).cycles
  refine (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ (le_inf (a := _) (b := _) ?_ inf_le_left) le_rfl).trans <| (excess_inf_right_le ..).trans <|
    (excess_preimage_le₄ _ (Z.prod Z) _).trans ?_) (h.excess_left_pencil r))
  · intro x m
    have k i : along U d a b (s i) x ∈ Z :=
      ⟨along_below h.w_mem h.ab h.le_mid (h.s_mem i) m.1, (isHom_along h.w_mem h.ab h.le_mid (h.s_mem i)).cycles m.2⟩
    simp [k]
  · exact two_mul (lower U d w b _) ▸ (excess_inf_inf ..).trans (add_le_add (excess_comap_le₄ ..) (excess_comap_le₄ ..))

theorem defect_le : (U.modulo (U.multiples univ h.w_mem)).defect (a + ∑ i, d i) e s ≤ lower U d w c (Fintype.card σ) + ε + ε + ε := by
  have mem {k} (l : k + ∑ i, d i ≤ W) {x} : x ∈ (U.multiples univ h.w_mem).obj (k + ∑ i, d i) ↔ last x ∈ (K k).bounds := by
    rw [← span_cube h.w_mem l (subset_refl _), ← preimage_last, Lin.Map.mem_preimage]
  rw [defect_two _ h.s_mem (degree_along h.ab) (degree_along h.bc) h.le]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (excess_mono₃ (fun x m => ?_) fun x m => ?_).trans ((excess_preimage_le₄ last ..).trans (h.excess_left_pencil _))
    · exact Lin.Map.mem_preimage.2 ⟨by simpa [along_last, mem h.le_mid] using m.2, last_mem (by simpa [cube] using m.1)⟩
    · simpa [mem h.le_left] using m
  · refine (excess_mono₃ (fun x m => ?_) (image_le_iff.2 fun x m => ?_)).trans ((excess_image_le₄ ((term univ).prod (term univ)) ..).trans h.excess_middle₂)
    · obtain ⟨t, t'⟩ := Lin.Sub.mem_prod.1 m.1
      exact Lin.Map.mem_image.2 ⟨last.prod last x, ⟨Lin.Sub.mem_prod.2 ⟨last_mem t, last_mem t'⟩, by simpa [along_last, mem h.le] using m.2⟩,
        by ext (_ | _) <;> simp⟩
    · obtain ⟨y, t, o⟩ := mem_image_sup.1 m
      obtain ⟨z, k, o⟩ := Cx.mem_bounds.1 o
      refine Lin.Map.mem_preimage.2 (mem_image_sup.2 ⟨_, mem_top.1 t univ, ?_⟩)
      simp only [← span_cube h.w_mem h.le_mid (subset_refl _), Cx.twice, Lin.Sub.mem_prod, pair_apply] at k o ⊢
      exact ⟨term_bounds (Cx.mem_bounds.2 ⟨_, k.1, o.1⟩), term_bounds (Cx.mem_bounds.2 ⟨_, k.2, o.2⟩)⟩
  · refine (excess_mono₃ (fun x m => ?_) (image_le_iff.2 fun x m => ?_)).trans ((excess_image_le₄ (term univ) ..).trans h.fibre)
    · exact Lin.Map.mem_image.2 ⟨last x, Cx.mem_cycles.2 ⟨last_mem m, by simp [cx, D_last]⟩, by simp⟩
    · obtain ⟨z, k, o⟩ := Cx.mem_bounds.1 m
      rw [h.fibre_bot] at o
      obtain ⟨y, t, o⟩ := mem_image_sup.1 o
      obtain ⟨t, t'⟩ := Lin.Sub.mem_prod.1 t
      rw [sub_right_comm] at o
      simp only [Lin.Map.mem_preimage, sup_assoc, mem_image_sup, ← span_cube h.w_mem h.le (subset_refl _)]
      refine ⟨_, mem_top.1 t' univ, _, neg_mem (mem_top.1 t univ), ?_⟩
      convert term_bounds (Cx.mem_bounds (X := K c) |>.2 ⟨z, k, o⟩) using 1
      simp; abel

end Row

end SteinbergRankThree.Picard.Homology
