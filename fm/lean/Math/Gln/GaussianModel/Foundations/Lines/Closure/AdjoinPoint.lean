import Gln.GaussianModel.Foundations.Lines.Closure.Limit
import Gln.GaussianModel.Foundations.Lines.Closure.Slices

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Filter Topology Lines.Closure
open Lines (Ind Space Flags shiftEmb isShift leftHalf rightHalf)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A : Flags Ω} [A.IsLine] {D : ℝ → (A.space.tens A.space).Sub} {𝔞 : A.space.Sub}
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem exists_slices (g : A.IsGraph A D) (ne : 𝔞 ≠ ⊤) : ∃ S : Slices 𝔞, ∀ {ι : Type} [Finite ι] (f : ι ↪ A.space.I) c,
    exc (S.mean.i (part ⊤ f)) (S.lim (.tens ⊤ 𝔞 ⊔ D c) f) ≤ (A.deg c).rank.toReal := by
  have T : A.IsTripod := Flags.IsLine.tripod
  have X := Space.Sub.isExcess (E := A.space)
  have le (t : ℝ) : (A.deg t).excess 𝔞 ≤ .ofReal (A.unit * t) := (X.mono le_rfl bot_le).trans (rank_deg A t).le
  have fin (t : ℝ) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le t)
  obtain ⟨s, p⟩ : ∃ s, ¬A.deg s ≤ 𝔞 := not_forall.1 fun h => ne (top_unique (T.union ▸ iSup_le h))
  choose t pos slow using fun n : ℕ => exists_slow (b := fun t => ((A.deg t).excess 𝔞).toReal)
    (fun _ _ l => ENNReal.toReal_mono (fin _) (X.mono (T.mono l) le_rfl)) (fun t l => ENNReal.toReal_le_of_le_ofReal (mul_nonneg T.unit_pos.le l) (le t))
    (ENNReal.toReal_pos (X.eq_zero.not.2 p) (fin s)) (Nat.one_div_pos_of_nat (n := n)) n
  choose F cov using fun n => (covers_deg A (t n)).exists
  let S : Slices 𝔞 := ⟨_, F, cov, fun n l => (pos n).ne' (by rw [X.of_le l]; rfl)⟩
  refine ⟨S, fun f c => ?_⟩
  have lim := Ind.tendsto_part (X := fun w => (A.deg w).1) (fun _ _ l => T.mono l) f
  rw [← sup_eq_right.2 (le_iSup_of_le 0 (A.deg 0).2.1 : _ ≤ ⨆ w, (A.deg w).1), ← Space.Sub.val_iSup, T.union] at lim
  refine le_of_tendsto' (((continuous_excess₃ S.mean.i.continuous continuous_const).tendsto _).comp lim) fun w =>
    S.excess_mean_lim_le (X := A.deg w) f (r := fun n => (A.deg c).rank.toReal * (1 + 1 / (n + 1)))
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add 1).const_mul (A.deg c).rank.toReal) (fun _ => by positivity) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop w] with n l
  calc _ ≤ ((A.deg c).tens (A.deg (n + t n))).excess (.tens ⊤ 𝔞 ⊔ D c) := by
        refine (Space.Sub.excess_mono ?_ le_rfl).trans (Space.Sub.isExcess.sup_left ..).le
        rw [Space.Sub.tens_sup]
        exact sup_le ((Space.Sub.tens_mono (T.mono l) le_rfl).trans ((tens_le g c ..).trans (sup_le_sup_left le_sup_right _)))
          (le_sup_of_le_right (le_sup_of_le_left (Space.Sub.tens_mono le_top le_rfl)))
    _ ≤ (A.deg c).rank * (A.deg (n + t n)).excess 𝔞 := (Space.Sub.excess_mono le_rfl (by simp)).trans (Space.Sub.excess_tens _ ⊥ ..).le
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (T.isSpace c).rank_ne_top, mul_assoc]
      have := ENNReal.ofReal_le_ofReal (slow n)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (fin _), ENNReal.ofReal_toReal (fin _)] at this; gcongr

omit [Tensor Ω] [Complete Ω] in
theorem part_equiv {I : Type} (X : Ind Ω I) (f : ι → I) (e : ι ≃ κ) : (X.part f).reindex e = X.part (f ∘ e.symm) := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  ext x; simp [Lines.place_apply, ← e.sum_comp]

theorem Slices.tens_le {E E' H G : Space Ω} {𝔞 : G.Sub} (S : Slices 𝔞) {Q : (E.tens G).Sub} {Y : (H.tens G).Sub} {σ τ : Site ↪ Site}
    {s t : Emb S.mean.N S.mean.N} (hs : IsShift σ s) (ht : IsShift τ t) (d : ∀ a b, σ a ≠ τ b) (p : H.I → E.I) (q : H.I → E'.I)
    (l : ((Q.1.shift (onLeft σ)).cross (E'.top.shift (τ.trans leftHalf))).pull (fun x : H.I × G.I => ((p x.1, x.2), q x.1)) ≤ Y.1)
    (f : ι ↪ E.I) (f' : κ ↪ E'.I) (h : μ ↪ H.I) (e : ι × κ ≃ μ) (hp : ∀ x, f (e.symm x).1 = p (h x)) (hq : ∀ x, f' (e.symm x).2 = q (h x)) :
    ((s (S.lim Q f)).tens (t (S.mean.i (part ⊤ f')))).reindex e ≤ S.lim Y h := by
  have k := isShift_fst.comp (isShift (Ω := Ω) τ)
  rw [lim, S.mean.shift hs (isShift _), ← map_shift (isShift τ) ht (S.mean.i.map_perm · _)]
  refine (S.mean.tens_le e fun n => On.indep (exists_eq_perm (isShift _) _).1 (exists_eq_perm k _).1 ?_).trans
    (S.mean.mono fun n => inf_le_left.trans (le_trans (Eq.le ?_) (Ind.part_mono l (Prod.map h (incl _)))))
  · refine Set.disjoint_range_iff.2 (forall_halves.2 ⟨by simpa, ?_⟩); simp only [onLeft_right]; simp [leftHalf, rightHalf]
  have := part_equiv ((Ind.shift (I := E.I × G.I) (onLeft σ) Q.1).cross (E'.top.shift (τ.trans leftHalf))) (Prod.map (f.prodMap (incl (S.F n))) f')
    (κ := μ × S.F n) ⟨fun p => (e (p.1.1, p.2), p.1.2), fun p => (((e.symm p.1).1, p.2), (e.symm p.1).2), fun _ => by simp, fun _ => by simp⟩
  rw [Ind.part_cross (f.prodMap _).injective f'.injective] at this
  refine .trans (congrArg₂ (fun a b => (Lin.Sub.tens a b).comap _) (Ind.part_map ..).symm ?_) (this.trans (.trans (congrArg _ ?_) (Ind.part_pull ..).symm))
  · exact (k.congr (isShift _) (on_univ _) fun _ _ => rfl).trans (Ind.part_map (shiftEmb Ω (τ.trans leftHalf)) ..).symm
  · exact funext fun x => Prod.ext (Prod.ext (hp _) rfl) (hq _)

def Slices.kernel (S : Slices 𝔞) (D : ℝ → (A.space.tens A.space).Sub) (c) (F : Finset A.space.I) := S.lim (.tens ⊤ 𝔞 ⊔ D c) (incl F)

theorem Slices.commute (S : Slices 𝔞) (g : A.IsGraph A D) (h : A.IsIdeal D 𝔞) (u v) (F F' : Finset A.space.I) :
    ((fst (S.kernel D u F)).tens (snd (S.mean.i (part ⊤ (incl F')))) ⊔ (fst (S.mean.i (part ⊤ (incl F)))).tens (snd (S.kernel D v F')) ⊔
      S.mean.i (part₂ (D (u + v)) (incl F) (incl F'))) ⊓ S.mean.i ((fst (part (A.deg u) (incl F))).tens (snd (part (A.deg v) (incl F')))) ≤
        S.mean.i (either (fst (part ⊥ (incl F))) (snd (part ⊥ (incl F')))) := by
  obtain ⟨Y, l, m, d, p, q⟩ := exists_kernel g h u v
  let f : F × F' ↪ (A.space.tens A.space).I := (incl F).prodMap (incl F')
  replace p := S.tens_le (E := A.space) (E' := A.space) (Y := Y) (Q := .tens ⊤ 𝔞 ⊔ D u) isShift_fst isShift_snd (by simp [leftHalf, rightHalf])
    Prod.fst Prod.snd p (incl F) (incl F') f (.refl _) (fun _ => rfl) fun _ => rfl
  replace q := S.tens_le (E := A.space) (E' := A.space) (Y := Y) (Q := .tens ⊤ 𝔞 ⊔ D v) isShift_snd isShift_fst (by simp [leftHalf, rightHalf])
    Prod.snd Prod.fst q (incl F') (incl F) f (.prodComm ..) (fun _ => rfl) fun _ => rfl
  rw [reindex_refl] at p; rw [tens_comm] at q
  have b : part ⊥ f ≤ _ := (part₂_mono bot_le (incl F) (incl F')).trans ((part₂_box ⊥ ⊥ (incl F) (incl F')).trans_le inf_le_left)
  have c : _ ≤ part ((A.deg u).tens (A.deg v)) f := le_part₂ (A.deg u) (A.deg v) (incl F) (incl F')
  exact (inf_le_inf (sup_le (sup_le p q) (S.le_lim f d)) (S.mean.i.mono c)).trans ((S.lim_inf f l m).trans (S.mean.i.mono b))

theorem proposition47 (g : A.IsGraph A D) (h : A.IsIdeal D 𝔞) (ne : 𝔞 ≠ ⊤) : ∃ (E : Ext Ω) (z : (A.map E.j).Point),
    (∀ {U : A.space.Sub} {c}, U.IsSpace → U.tens ⊤ ≤ .tens ⊤ 𝔞 ⊔ D c → U.map E.j ≤ z.step c) ∧
      (𝔞 = ⊥ → ∀ a : A.Point, ¬(A.deg 2 ⊓ a.step 1).map E.j ≤ z.step 1) := by
  have T : A.IsTripod := Flags.IsLine.tripod
  obtain ⟨S, small⟩ := exists_slices g ne
  let P := S.kernel D
  have split {U : A.space.Sub} {c F} (cov : Covers U (incl F)) (r : U.rank = (A.deg c).rank) (l : (.tens ⊤ 𝔞 ⊔ D c) ⊓ U.tens ⊤ ≤ .tens ⊤ 𝔞) :
      Splits (S.mean.i (part ⊥ (incl F))) (S.mean.i (part U (incl F))) (S.mean.i (part ⊤ (incl F))) (P c F) :=
    S.splits (incl F) le_sup_left l ((small _ c).trans_eq (by rw [← r, U.rank_eq, cov.excess_eq, ENNReal.toReal_ofReal (exc_nonneg ..)]))
  have comm {u v F F'} (a : Covers (A.deg u) (incl F)) (b : Covers (A.deg v) (incl F')) :=
    S.mean.flat.commute (split a rfl (ideal h u)) (split b rfl (ideal h v))
      (by simpa [tens] using S.mean.i.mono (part₂_le (D (u + v)) (incl F) (incl F'))) (S.commute g h u v F F')
  let 𝒞 {ι : Type} [Finite ι] (X : S.mean.N.Sub ι) := ∃ c F, Covers (A.deg c) (incl F) ∧ ∃ _ : F = ι, HEq (P c F) X
  have mem {c F} (a : Covers (A.deg c) (incl F)) : 𝒞 (P c F) := ⟨c, F, a, rfl, .rfl⟩
  obtain ⟨E, φ, o⟩ := S.mean.flat.specialise 𝒞 (by rintro _ _ _ ⟨c, F, a, rfl, ⟨⟩⟩; exact S.mean.flat.sparse (split a rfl (ideal h c)))
    (by rintro _ _ _ _ _ _ ⟨u, F, a, rfl, ⟨⟩⟩ ⟨v, F', b, rfl, ⟨⟩⟩; exact (comm a b).1)
  obtain ⟨z, e⟩ := IsPoint.exists (A := A) (D := D) (j := E.j) (Z := fun c F => φ (P c F)) ⟨fun c F a => o.splits (mem a) (split a rfl (ideal h c)),
    fun l m a b => o.le_comap (mem a) (mem b) (S.lim_into (sup_le_sup_left (g.flag.anti m) _) l), fun a b => o.box (mem a) (mem b) (comm a b).2⟩ g
  have key {U : A.space.Sub} {c F} (a : Covers U (incl F)) (b : Covers (A.deg c) (incl F)) :
      U.map E.j ≤ z.step c ↔ E.j (part U (incl F)) ≤ φ (P c F) := by rw [← e c F b, ← part_map]; exact ((covers_map E.j).2 a).le_iff
  refine ⟨E, z, fun {U c} s l => ?_, fun zero a l => ?_⟩
  · obtain ⟨F, a, b⟩ := ((eventually_covers s).and (covers_deg A c)).exists
    exact (key a b).2 (o.le (mem b) (S.le_lim _ l))
  obtain ⟨F, c, b⟩ := ((covers_deg A 2).and (covers_deg A 1)).exists
  replace c := c.mono (inf_le_left (b := a.step 1))
  have s := o.splits (mem b) (split c (rank_step a) (by rw [zero, Space.Sub.tens_bot, bot_sup_eq, inf_comm, step_inf g a]))
  have := Space.Sub.rank_eq_zero.2 (le_bot_iff.1 (c.le_iff.2 (E.j.le_iff.1 ((le_inf ((key c b).1 l) le_rfl).trans s.inf.le))))
  simp [rank_step, rank_deg, T.unit_pos.not_ge] at this

end GaussianFoundations.NewPoints
