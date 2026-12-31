import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.DefinableFunctional
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.ApproximateComplements
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.LowSlopeSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} [NeZero d] {e g g' : Point} {W : Stage F}
  {I J : W.Part} {𝒟 : Family W} {u : W.Endo e} {γ : ℝ}

open Stage

local notation "𝐞" => Dir.by Dir.one 1

omit [NeZero d] in
theorem Family.Def.len_map (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (op : 𝒟.Op u) (k : 𝒟.Def (g + e) J) :
    exc (g + e) (u.map I ⊔ J) 𝒟.bot + exc g (I ⊓ u.comap J) 𝒟.bot = exc g I 𝒟.bot + exc (g + e) J 𝒟.bot := by
  rw [excess_sup_left₂, sup_of_le_left (k.bot_le fine), h.excess_map_eq_comap_of_def fine k, excess_eq_size_sub_size_inf g I, excess_eq_size_sub_size_of_le (h.bot_le fine),
    excess_eq_size_sub_size_of_le (le_inf (h.bot_le fine) (u.gc.le_u ((fine.map_bot op).trans (k.bot_le fine))))]; ring

omit [NeZero d] in
theorem Family.Def.grow_map (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (op : 𝒟.Op u) (k : 𝒟.Def (g + e) J) {i : Dir} (n : i ≠ .slow) :
    𝒟.grow i (g + e) (u.map I ⊔ J) + 𝒟.grow i g (I ⊓ u.comap J) ≤ 𝒟.grow i g I + 𝒟.grow i (g + e) J := by
  have z : i.by 1 .slow = 0 := Pi.single_eq_of_ne' n _
  simp only [Family.grow, fine.span_map_sup op, add_right_comm g e]
  rw [← (h.span fine z).len_map fine op (add_right_comm g e _ ▸ k.span fine z)]
  exact add_le_add le_rfl (excess_mono₂ (le_inf (𝒟.span_mono _ inf_le_left) (u.gc.le_u (fine.map_span_le op (u.gc.l_le inf_le_right) _))) le_rfl _)

structure Deform (F : Frame ι X H) extends Setup F where
  τ : ι → Transport.Test H
  bounds : F.Bounds w τ A
  ε : ℝ
  pos : 0 ≤ ε
  small : toSetup.C₁ * ε ≤ 1 / 2

namespace Deform

variable (Δ : Deform F) (𝒟)

def rank (g : Point) (I : W.Part) : ℝ := 𝒟.hull (Δ.test Δ.τ) Δ.C₀ g I - Δ.test Δ.τ g 𝒟.bot

def φ (g : Point) (I : W.Part) : ℝ := (1 - Δ.C₁ * Δ.ε) * 𝒟.grow .one g I + Δ.ε * Δ.rank 𝒟 g I

@[ext] structure At (Δ : Deform F) (𝒟 : Family W) (g : Point) where
  val : W.Part
  isDef : 𝒟.Def g val

instance : Lattice (Δ.At 𝒟 g) where
  __ := PartialOrder.lift At.val fun _ _ => At.ext
  sup I J := ⟨_, I.2.sup J.2⟩
  inf I J := ⟨_, I.2.inf J.2⟩
  le_sup_left I J := le_sup_left (a := I.1) (b := J.1)
  le_sup_right I J := le_sup_right (a := I.1) (b := J.1)
  sup_le I J K := sup_le (a := I.1) (b := J.1) (c := K.1)
  inf_le_left I J := inf_le_left (a := I.1) (b := J.1)
  inf_le_right I J := inf_le_right (a := I.1) (b := J.1)
  le_inf I J K := le_inf (c := I.1) (a := J.1) (b := K.1)

variable {𝒟} [fits : Δ.Fits 𝒟]

theorem isTest : 𝒟.IsTest (Δ.test Δ.τ) Δ.C₀ := Δ.toSetup.isTest Δ.bounds

theorem rank_map (op : 𝒟.Op u) (z : e .slow = 0) (h : 𝒟.Def g I) (k : 𝒟.Def (g + e) J) :
    Δ.rank 𝒟 (g + e) (u.map I ⊔ J) + Δ.rank 𝒟 g (I ⊓ u.comap J) ≤ Δ.rank 𝒟 g I + Δ.rank 𝒟 (g + e) J := by
  simp only [rank]; linarith [Δ.isTest.hull_map z op h k]

theorem rank_sub_le (h : 𝒟.Def g I) (k : 𝒟.Def g J) : Δ.rank 𝒟 g J - Δ.rank 𝒟 g I ≤ 2 * Δ.C₁ * exc (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I) := by
  rw [rank, rank, sub_sub_sub_cancel_right]
  exact (Δ.isTest.hull_sub h k).trans (mul_le_mul_of_nonneg_right (by rw [Setup.C₁]; nlinarith [Δ.C₀_pos, d.cast_nonneg (α := ℝ)]) (excess_nonneg₃ ..))

theorem rank_sub (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) :
    Δ.rank 𝒟 g J - Δ.rank 𝒟 g I ∈ Set.Icc 0 (2 * Δ.C₁ * (𝒟.grow .one g J - 𝒟.grow .one g I)) :=
  ⟨by simpa [rank] using Δ.isTest.hull_mono k l, 𝒟.grow_sub l .. ▸ Δ.rank_sub_le h k⟩

theorem φ_map (op : 𝒟.Op u) (z : e .slow = 0) (h : 𝒟.Def g I) (k : 𝒟.Def (g + e) J) :
    Δ.φ 𝒟 (g + e) (u.map I ⊔ J) + Δ.φ 𝒟 g (I ⊓ u.comap J) ≤ Δ.φ 𝒟 g I + Δ.φ 𝒟 (g + e) J := by
  simp only [φ]
  linarith [mul_le_mul_of_nonneg_left (Δ.rank_map op z h k) Δ.pos, mul_le_mul_of_nonneg_left (h.grow_map (i := .one) fits.fine op k nofun) (a := 1 - Δ.C₁ * Δ.ε) (by linarith [Δ.small])]

theorem φ_sub_le (h : 𝒟.Def g I) (k : 𝒟.Def g J) : Δ.φ 𝒟 g J - Δ.φ 𝒟 g I ≤ 2 * exc (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I) := by
  simp only [φ, Family.grow]
  nlinarith [mul_le_mul_of_nonneg_left (Δ.rank_sub_le h k) Δ.pos, Δ.small, excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I),
    mul_le_mul_of_nonneg_left (excess_triangle₃ (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I) 𝒟.bot) (a := 1 - Δ.C₁ * Δ.ε) (by linarith [Δ.small])]

theorem le_φ_sub (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) : exc (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I) ≤ 2 * (Δ.φ 𝒟 g J - Δ.φ 𝒟 g I) := by
  have := excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I)
  rw [← 𝒟.grow_sub l] at this ⊢
  simp only [φ]; linarith [mul_nonneg Δ.pos (Δ.rank_sub h k l).1, mul_le_mul_of_nonneg_left Δ.small this]

theorem abs_phi_sub_le_of_firm (h : 𝒟.Def g I) (k : 𝒟.NoLowSlopeAbove g I γ) :
    |Δ.φ 𝒟 g I - (𝒟.grow .one g I + Δ.ε * (Δ.test Δ.τ g I - Δ.test Δ.τ g 𝒟.bot - Δ.C₀ * exc g I 𝒟.bot))| ≤ Δ.ε * (5 * Δ.C₀ * γ) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Δ.isTest.abs_hull_sub_saturatedValue_le h k) Δ.pos)
  rw [← abs_of_nonneg Δ.pos, ← abs_mul, abs_of_nonneg Δ.pos, φ, rank, Family.saturatedValue, Setup.C₁]; ring_nf

theorem sum_φ_le {κ : Type} {s : Finset κ} {p : κ → ℝ} {τ : κ → ι → Transport.Test H} (b : ∀ j, F.Bounds Δ.w (τ j) Δ.A) (z : ∀ j ∈ s, 0 ≤ p j) (one : ∑ j ∈ s, p j = 1)
    (e : Δ.τ = ∑ j ∈ s, p j • τ j) (h : 𝒟.Def g I) : ∑ j ∈ s, p j * { Δ with τ := τ j, bounds := b j }.φ 𝒟 g I ≤ Δ.φ 𝒟 g I := by
  have lin {J} (k : 𝒟.Def g J) : ∑ j ∈ s, p j * Δ.test (τ j) g J = Δ.test Δ.τ g J := by
    by_cases l : 1 ≤ g .slow
    · exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (Δ.tendsto_test (b j) k l).const_mul _)
        ((Δ.tendsto_test Δ.bounds k l).congr fun _ => e ▸ Frame.Bounds.test_sum (fun j _ => b j) ..)
    · simp [Setup.test, l]
  have : ∑ j ∈ s, p j * 𝒟.hull (Δ.test (τ j)) Δ.C₀ g I ≤ 𝒟.hull (Δ.test Δ.τ) Δ.C₀ g I := le_csInf ⟨_, I, ⟨h, le_rfl⟩, rfl⟩ <| Set.forall_mem_image.2 fun J m =>
    (Finset.sum_le_sum fun j k => mul_le_mul_of_nonneg_left ((Δ.toSetup.isTest (b j)).hull_le m.1 m.2) (z j k)).trans_eq <| by
      simp only [Family.saturatedValue, mul_add (p _), mul_sub (p _), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul, lin m.1]
  simp only [φ, rank, mul_add (p _), mul_left_comm (p _) Δ.ε, mul_sub (p _), Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul,
    lin (.bot h.has)]
  have := Δ.pos; gcongr

omit [NeZero d] in
theorem map_one (I : W.Part) : (Scalar.one W).endo.map I = I := (Scalar.map_le ..).antisymm fun N m => ⟨N, m, (Scalar.push_one N).ge⟩

omit [NeZero d] in
theorem comap_one (I : W.Part) : (Scalar.one W).endo.comap I = I := eq_of_forall_le_iff fun _ => by rw [← Endo.gc, map_one]

instance : Row (Δ.At 𝒟 g) where
  len I := exc g I.1 𝒟.bot
  φ I := Δ.φ 𝒟 g I.1
  wide I := 𝒟.grow .two g I.1
  len_mono _ _ h := excess_mono₂ h le_rfl g
  φ_mono I J h := by linarith [Δ.le_φ_sub I.2 J.2 h, excess_nonneg₃ (g + 𝐞) (𝒟.span 𝐞 J.1) (𝒟.span 𝐞 I.1)]
  wide_mono _ _ h := excess_mono₂ (𝒟.span_mono _ h) le_rfl _
  len_mod I J := by simpa only [map_one, comap_one, add_zero] using! I.2.len_map fits.fine (fits.fine.scalar (.one W)) ((add_zero g).symm ▸ J.2 : 𝒟.Def _ J.1)
  φ_mod I J := by simpa only [map_one, comap_one, add_zero] using! Δ.φ_map (fits.fine.scalar (.one W)) rfl I.2 ((add_zero g).symm ▸ J.2 : 𝒟.Def _ J.1)
  wide_mod I J := by
    simpa only [map_one, comap_one, add_zero] using! I.2.grow_map (i := .two) fits.fine (fits.fine.scalar (.one W)) ((add_zero g).symm ▸ J.2 : 𝒟.Def _ J.1) nofun

def map (op : 𝒟.Op u) (has : 𝒟.Has g) (z : e .slow = 0) (h : g + e = g') : Products.Map (Δ.At 𝒟 g) (Δ.At 𝒟 g') where
  map I := ⟨u.map I.1 ⊔ 𝒟.bot, h ▸ I.2.map z op⟩
  comap J := ⟨u.comap J.1, .comap z op has (h ▸ J.2)⟩
  gc I J := (sup_le_iff (c := J.1)).trans ((and_iff_left (J.2.bot_le fits.fine)).trans (u.gc I.1 J.1))
  le w I J := by
    cases h
    change w.m * Δ.φ 𝒟 _ (u.map I.1 ⊔ 𝒟.bot ⊔ J.1) + w.s * 𝒟.grow _ _ (u.map I.1 ⊔ 𝒟.bot ⊔ J.1) - w.l * exc _ (u.map I.1 ⊔ 𝒟.bot ⊔ J.1) _ +
      (w.m * Δ.φ 𝒟 _ (I.1 ⊓ u.comap J.1) + w.s * 𝒟.grow _ _ (I.1 ⊓ u.comap J.1) - w.l * exc _ (I.1 ⊓ u.comap J.1) _) ≤ _
    simp only [sup_assoc, sup_of_le_right (J.2.bot_le fits.fine), Weight.val, Row.φ, Row.len, Row.wide]
    linarith [mul_le_mul_of_nonneg_left (Δ.φ_map op z I.2 J.2) w.m_nonneg, mul_le_mul_of_nonneg_left (I.2.grow_map (i := .two) fits.fine op J.2 nofun) w.s_nonneg,
      congrArg (w.l * ·) (I.2.len_map fits.fine op J.2)]

def span (e : Point) (z : e .slow = 0) (h : g + e = g') (I : Δ.At 𝒟 g) : Δ.At 𝒟 g' := ⟨𝒟.span e I.1, h ▸ I.2.span fits.fine z⟩

theorem val_congr (w : Weight) {I J : Δ.At 𝒟 g} (h : gap g I.1 J.1 = 0) : w.val I = w.val J := by
  have key {I J : Δ.At 𝒟 g} (h : Sits g I.1 J.1) : Row.φ I ≤ Row.φ J ∧ Row.wide I ≤ Row.wide J ∧ Row.len I ≤ Row.len J :=
    have s e : Sits _ (𝒟.span e I.1) (𝒟.span e J.1) := (h.span e).sup (.of_le le_rfl)
    ⟨by simpa [(s _).eq] using! Δ.φ_sub_le J.2 I.2, (s _).excess_le_excess₂ (.of_le le_rfl), h.excess_le_excess₂ (.of_le le_rfl)⟩
  obtain ⟨a, b⟩ := (gap_eq_zero.1 h).imp key key
  rw [Weight.val, a.1.antisymm b.1, a.2.1.antisymm b.2.1, a.2.2.antisymm b.2.2]; rfl

theorem cover (z : e .slow = 0) (h : g + e = g') {ζ : ℝ} {k : ℕ} (big : exc g' ⊤ 𝒟.bot < k * ζ) ⦃A I : Δ.At 𝒟 g⦄ (l : A ≤ I) :
    ∃ Y, A ≤ Y ∧ Y ≤ I ∧ Row.len I - Row.len Y ≤ ζ ∧ ∀ ⦃w η⦄, Low w A I η →
      ∃ C, Δ.span e z h Y ≤ C ∧ C ≤ Δ.span e z h I ∧ Low w (Δ.span e z h A) C (k * η) := by
  classical
  cases h
  obtain ⟨s, x, card, small, sits⟩ := exists_cover g e I.1 (𝒟.span e A.1) ((excess_eq_size_sub_size_of_le le_top _).ge.trans_lt ((excess_mono₂ le_rfl le_sup_right _).trans_lt big))
  let f (x : W.Scalar e) := Δ.map (fits.fine.scalar x) I.2.has z rfl
  have key (s : Finset (W.Scalar e)) : ∃ C : Δ.At 𝒟 (g + e), C.1 = s.sup (·.endo.map I.1) ⊔ 𝒟.span e A.1 ∧ C ≤ Δ.span e z rfl I ∧
      ∀ ⦃w η⦄, Low w A I η → Low w (Δ.span e z rfl A) C (s.card * η) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨Δ.span e z rfl A, (bot_sup_eq _).symm, 𝒟.span_mono e l, fun _ _ _ => by simpa using Low.of_le le_rfl⟩
    | cons x s _ ih =>
      obtain ⟨C, a, b, c⟩ := ih
      have le (I : Δ.At 𝒟 g) : (f x).map I ≤ Δ.span e z rfl I := sup_le_sup_right (map_le_span x I.1) _
      refine ⟨(f x).map I ⊔ C, show x.endo.map I.1 ⊔ 𝒟.bot ⊔ C.1 = _ from ?_, sup_le (le I) b, fun _ _ h => ((h.map _ (le A)).sup (c h)).mono le_rfl (by
        rw [Finset.card_cons]; push_cast; linarith)⟩
      rw [sup_assoc, sup_of_le_right (C.2.bot_le fits.fine), a, Finset.sup_cons, sup_assoc]
  obtain ⟨B, b, -⟩ := key s
  obtain ⟨C, c, le, low⟩ := key (insert x s)
  rw [Finset.sup_insert, sup_assoc] at c
  rw [← c, ← b] at sits
  rw [← b] at small
  let Y := I ⊓ (f x).comap B
  refine ⟨Y, le_inf l (x.endo.gc.le_u ((map_le_span x A.1).trans (le_of_le_of_eq (le_sup_of_le_right le_sup_left) b.symm))), inf_le_left, ?_, fun w η h =>
    ⟨Δ.span e z rfl Y ⊔ C, le_sup_left, sup_le (𝒟.span_mono e (inf_le_left (a := I.1))) le, fun N n => ?_⟩⟩
  · exact sub_le_iff_le_add.2 ((excess_triangle₃ g I.1 Y.1 _).trans (add_le_add_left ((excess_inf_right_le₂ ..).trans (by rw [excess_self₂, zero_add]; exact small)) _))
  · have k : gap (g + e) (𝒟.span e (I.1 ⊓ x.endo.comap B.1) ⊔ C.1 ⊔ N.1) (C.1 ⊔ N.1) = 0 := gap_eq_zero.2
      ⟨((sits.sup_le (.of_le (C.2.bot_le fits.fine))).sup_le (.of_le le_rfl)).sup (.of_le le_rfl), .of_le (sup_le_sup_right le_sup_right N.1)⟩
    rw [Δ.val_congr w (I := Δ.span e z rfl Y ⊔ C ⊔ N) (J := C ⊔ N) k]
    exact (low h n).trans (mul_le_mul_of_nonneg_right (mod_cast (s.card_insert_le x).trans card) h.nonneg)

theorem isSpan (z : e .slow = 0) (h : g + e = g') : IsSpan (Δ.span (𝒟 := 𝒟) e z h) :=
  ⟨fun _ _ l => 𝒟.span_mono e l, fun p => (exists_lt_nsmul p (exc g' ⊤ 𝒟.bot)).imp fun k l => Δ.cover z h (nsmul_eq_mul k (_ : ℝ) ▸ l)⟩

end Deform

end FormsAsCovers.Summit.Products.Lat
