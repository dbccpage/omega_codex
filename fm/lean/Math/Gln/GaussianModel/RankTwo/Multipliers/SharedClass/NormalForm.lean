import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls Varieties.Printed.Sheaves

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y Z : Sys Ω} {N N' A A' Q : Ω.Sub Unit} {c d : ℝ}

structure Cheaper (k F : SubField Ω) (X Y : Sys Ω) : Prop where
  covers : Covers k 0 Y X
  tilt (h : Height k F) {Λ : ℝ} : 0 ≤ Λ → h.tilt X Λ ≤ h.tilt Y Λ

theorem Cheaper.trans (h : Cheaper k F X Y) (h' : Cheaper k F Y Z) : Cheaper k F X Z :=
  ⟨by simpa using h'.1.trans h.1, fun i _ l => (h.2 i l).trans (h'.2 i l)⟩

instance : IsTrans _ (Cheaper k F) := ⟨fun _ _ _ => .trans⟩

abbrev Alike (k F : SubField Ω) := AntisymmRel (Cheaper k F)

theorem alike (e : ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ, 0 ≤ Λ → (X * M).hull k Λ = (Y * M).hull k Λ) (t : ∀ (h : Height k F) Λ, 0 ≤ Λ → h.tilt X Λ = h.tilt Y Λ) :
    Alike k F X Y := ⟨⟨fun M m Λ l => by simp [e M m Λ l], fun h _ l => (t h _ l).le⟩, fun M m Λ l => by simp [e M m Λ l], fun h _ l => (t h _ l).ge⟩

def Near (d : ℝ) (X Y : Sys Ω) : Prop := ∃ N A A', sys N A = X ∧ sys N A' = Y ∧ dist (N ⊓ A) (N ⊓ A') ≤ d

namespace Near

theorem exists_kernel (h : Near d (sys N A) Y) : ∃ A', sys N A' = Y ∧ dist (N ⊓ A) (N ⊓ A') ≤ d := by
  obtain ⟨M, B, B', e, rfl, h⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  exact ⟨perm g B', by simp, by rwa [← Hom.map_inf, ← Hom.map_inf, Emb.dist_eq]⟩

theorem mono (h : Near c X Y) (l : c ≤ d) : Near d X Y := have ⟨_, _, _, a, b, h⟩ := h; ⟨_, _, _, a, b, h.trans l⟩
theorem symm (h : Near d X Y) : Near d Y X := have ⟨_, _, _, a, b, h⟩ := h; ⟨_, _, _, b, a, (dist_comm ..).trans_le h⟩
theorem size_eq (h : Near d X Y) : Y.size = X.size := by obtain ⟨_, _, _, rfl, rfl, -⟩ := h; simp

theorem rank_le (h : Near d X Y) : X.rank ≤ Y.rank + d := by
  obtain ⟨N, A, A', rfl, rfl, h⟩ := h
  rw [dist_inf_eq] at h
  rw [rank_sys, rank_sys]; linarith [excess_le_add_inf₂ N A A', exc_nonneg (N ⊓ A) A']

theorem trans (h : Near c X Y) (h' : Near d Y Z) : Near (c + d) X Z := by
  obtain ⟨N, A, A', rfl, rfl, h⟩ := h
  obtain ⟨B, rfl, l⟩ := h'.exists_kernel
  exact ⟨_, _, _, rfl, rfl, (dist_triangle ..).trans (add_le_add h l)⟩

theorem mul_right (h : Near d X Y) (M : Sys Ω) : Near (d * M.rank) (X * M) (Y * M) := by
  obtain ⟨N, A, A', rfl, rfl, h⟩ := h
  obtain ⟨P, B, S, n, a, -, a', p, b, rfl⟩ := M.exists_apart₄ N A N A'
  refine ⟨_, _, _, (sys_mul n a p b).symm, (sys_mul n a' p b).symm, ?_⟩
  rw [dist_kernel_inf_sup n a a' p b, rank_sys]; exact mul_le_mul_of_nonneg_right h (exc_nonneg ..)

theorem alike (h : Near 0 X Y) (x : X.Over k F) (y : Y.Over k F) : Alike k F X Y := by
  obtain ⟨N, A, A', rfl, rfl, e⟩ := h
  rw [dist_le_zero] at e
  rw [over_sys] at x y
  refine Sys.alike (fun M m Λ l => hull_mul_congr x.1 m.source l e) fun h Λ _ => ?_
  rw [h.tilt_sys (h.le x.1) x.2.1, h.tilt_sys (h.le x.1) y.2.1, ← h.emb.map_inf (h.le x.1) x.2.1, ← h.emb.map_inf (h.le x.1) y.2.1, ← excess_self_inf₃ N A, e, excess_self_inf₃]

end Near

variable [Complete Ω] (rich : k.Rich)
include rich

theorem alike_mul_const (x : X.Over k F) (q : k Q) (z : Q ≠ ⊥) : Alike k F (X * sys Q ⊥) X :=
  alike (fun M m Λ l => by rw [mul_right_comm, hull_mul_const rich (x.top.mul m).source (over_const q z) l]) fun h _ => h.tilt_mul_const rich x q z

theorem cheaper_iso {R : Ω.Sub (Unit ⊕ Unit)} (r : k R) (iso : GraphIso R ⊥ N ⊥ N') (a : F A) (le : A ≤ N) : Cheaper k F (sys N' (R.relImage A)) (sys N A) := by
  obtain ⟨f, m, sub, -⟩ := rich.exists_extension r iso.slack
  have e {X} (l : X ≤ N) : R.relImage X = f.image X := by
    ext y
    simp only [mem_relImage, Lin.Map.mem_image]
    refine exists_congr fun x => and_congr_right fun m => ⟨fun h => Lin.Map.rel_graph.1 (sub h), fun h => ?_⟩
    obtain ⟨z, h'⟩ := iso.mem_source.1 (l m)
    rwa [← h, Lin.Map.rel_graph.1 (sub h')]
  have n : k N := iso.source ▸ k.map r
  have rank := iso.excess_relImage le_rfl (bot_le (a := A))
  rw [← iso.relImage_source]
  rw [e le, e le_rfl] at rank ⊢
  refine ⟨fun M _ Λ l => ?_, fun h Λ l => ?_⟩
  · simp only [hull_eq_div, rank_mul, rank_sys, rank, zero_mul, add_zero]
    exact div_le_div_of_nonneg_right (unnormalizedHull_image_le m l ..) (mul_nonneg (exc_nonneg ..) M.rank_nonneg)
  · have mem {X} (x : F X) : F (f.image X) := Class.HasMap.image (P := F.toClass) (h.le m) x
    rw [h.tilt_sys (mem (h.le n)) (mem a), h.tilt_sys (h.le n) a, rank, ← h.emb.map_inf (h.le n) a, ← h.emb.map_inf (mem (h.le n)) (mem a),
      inf_eq_right.2 le, inf_eq_right.2 (f.image_mono le)]
    exact div_le_div_of_nonneg_right (tiltHt_image_le h m a l) (exc_nonneg ..)

theorem exists_normal' (packs : k.HasPackings) (sub : k ≤ F) (x : X.Over k F) : ∃ Q Y : Ω.Sub Unit, (k Q ∧ Q ≠ ⊥) ∧ F Y ∧ (1 - rk Y) * X.size = X.rank ∧
    ∀ Z, (sys ⊤ Z).Over k F → ∃ G : Sys Ω, G.Over k F ∧ G.rank = (1 - rk Z) * (X.size * rk Q) ∧
      Alike k F G (sys ⊤ Z) ∧ Near (dist Z Y * (X.size * rk Q)) G (X * sys Q ⊥) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨kn, fa, pos⟩ := over_sys.1 x
  obtain ⟨S, s, n, a⟩ := exists_sites N A
  obtain ⟨c, m, -⟩ := rich.exists_cancel (Class.bot _) kn (bot_lt_iff_ne_bot.2 (by rintro rfl; simp [exc] at pos)) s (Class.bot _) n s
  have scale := c.scale
  have n0 := c.pos
  have inj := c.injective
  have range := c.range
  simp only [rk_bot, sub_zero, pow_bot, sup_bot_eq, bot_sup_eq] at scale n0 inj range
  have q := On.compl c.on_Q c.disjoint
  refine ⟨c.Q, c.down A, ⟨m.2, fun e => by simp [e] at scale⟩, (m.mono sub).down (Class.bot _) fa, ?_, fun Z z => ?_⟩
  · rw [c.rk_down (c.off_new a), show N.pow Unit = N by ext; simp]
    simp [sub_mul, n0.ne', excess_eq_rank_sub_rank_inf₂, inf_comm]
  have : NeZero c.n := ⟨fun e => by simp [e] at scale⟩
  obtain ⟨T, t, new, oz⟩ := Site.exists_large ((Site.eventually_subset (s.union c.countable)).and (eventually_on Z))
  obtain ⟨Φ, p, kp, off⟩ : ∃ Φ : Ω.Sub (Fin c.n ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Tᶜ Φ := by
    obtain ⟨Φ, p, kp⟩ := packs (Fin c.n)
    obtain ⟨g, -, o⟩ := Maass.exists_perm_off t (X := (⊤ : Ω.Sub Unit)) (Class.top _) Φ
    exact ⟨_, p.perm g, k.perm_mem g kp, o⟩
  have ⟨on, oa⟩ := And.intro (On.mono (On.inl n) new) (On.mono (On.inl a) new)
  have oq := Class.inf _ on (On.mono (On.inr c.on_Q) new)
  have unit (X : Ω.Sub Unit) : X.pow Unit = X := by ext; simp
  let R := Φ.relComp c.ψ.graph
  have r : k R := Class.relComp _ kp m.1
  have image {X Y} (o : On T Y) (e : c.ψ.image X = Y.pow _) : R.relImage X = Y := by
    rw [← unit Y, ← p.packs.pack_pow (On.indep_compl o off).symm, ← e]
    ext; simp [R, mem_pack, Lin.Sub.Rel, Lin.Map.image]
  have top : R.map .snd = N ⊓ c.Q := R.relImage_top.symm.trans (image oq range)
  have iso : GraphIso R ⊥ (R.map .fst) ⊥ (N ⊓ c.Q) := ⟨rfl, bot_unique fun y h => by
    obtain ⟨_, e, h⟩ := rel_relComp.1 (mem_comap_inl.1 h)
    exact inj.le (by simpa [(p.packs.zero_iff h).2 rfl] using e), top, R.relImage_bot.symm.trans (image (Class.bot _) (by ext; simp [eq_comm]))⟩
  have rank : rk (packBase Φ) = rk N * rk c.Q := by rw [p.rk_base, Nat.card_fin]; exact inv_eq_of_mul_eq_one_right (by linarith)
  have source : packBase Φ = R.map .fst := by
    suffices l : packBase Φ ≤ R.map .fst from l.antisymm (excess_eq_zero₂.1 (by simpa [excess_of_ge₂ l, sub_eq_zero, rank, (On.indep_compl n q).rk_inf] using iso.rk_sub))
    intro y h
    obtain ⟨w, g, h⟩ := mem_map_fst.1 ((map_inf_pow (f := .fst) (On.indep_compl (On.mono c.on_ψ new) off).base).ge
      ⟨mem_map_fst.2 ⟨c.ψ y, Lin.Map.rel_graph.2 rfl⟩, by simpa using h⟩)
    obtain ⟨v, h⟩ := (p.packs.source w).2 (mem_pow.2 fun i => mem_pow.1 h (.inr i))
    exact mem_map_fst.2 ⟨v, rel_relComp.2 ⟨w, g, h⟩⟩
  rw [← source] at iso
  have kb := Class.packBase _ kp
  have ob := Class.packBase _ off
  have ⟨_, fz, _⟩ := over_sys.1 z
  have fy := F.inf fz (sub kb)
  have fg : F (R.relImage (Z ⊓ packBase Φ)) := Class.relImage _ (sub r) fy
  have prod : sys ⊤ Z * sys (packBase Φ) ⊥ = sys (packBase Φ) Z := by simp [sys_mul (Class.top _) oz ob (Class.bot _)]
  have o := z.mul (over_const kb p.base_ne_bot)
  have pos : 0 < exc (packBase Φ) (Z ⊓ packBase Φ) := by simpa using (over_sys.1 (prod ▸ o)).2.2
  refine ⟨sys (N ⊓ c.Q) (R.relImage (Z ⊓ packBase Φ)), over_sys.2 ⟨k.inf kn m.2, fg, by rwa [← iso.relImage_source, iso.excess_relImage le_rfl bot_le]⟩, ?_, ?_,
    _, _, A, rfl, by simp [sys_mul n a q (Class.bot _)], ?_⟩
  · rw [rank_sys, ← iso.relImage_source, iso.excess_relImage le_rfl bot_le, excess_inf_self₂, ← rank_sys, ← prod]
    simp [exc, rank]
  · refine .trans ⟨cheaper_iso rich r iso fy inf_le_right, ?_⟩
      ((Near.alike ⟨_, _, _, rfl, prod.symm, by simp [inf_comm]⟩ (over_sys.2 ⟨kb, fy, pos⟩) o).trans (alike_mul_const rich z kb p.base_ne_bot))
    simpa [iso.relPreimage_relImage] using cheaper_iso rich (Class.relSymm _ r) iso.symm fg iso.relImage_le
  · have e : R.relImage (c.down A ⊓ packBase Φ) = N ⊓ c.Q ⊓ A := by
      rw [iso.relImage_inf bot_le, iso.relImage_source, inf_eq_left.2 iso.relImage_le]
      refine image (Class.inf _ oq oa) ?_
      rw [show c.down A = c.ψ.preimage (A.pow _) by ext; simp [c.mem_down], Lin.Map.image_preimage, range, pow_inf _ A]
    rw [inf_eq_right.2 iso.relImage_le, ← e, iso.dist_relImage ⟨bot_le, inf_le_right⟩ ⟨bot_le, inf_le_right⟩, size_sys, ← rank]
    simpa only [unit] using (dist_inf_pow (On.indep_compl oz ob) (On.indep_compl (On.mono (c.on_down oa) (Set.union_subset new subset_rfl)) ob)).le

end Maass.Sys
