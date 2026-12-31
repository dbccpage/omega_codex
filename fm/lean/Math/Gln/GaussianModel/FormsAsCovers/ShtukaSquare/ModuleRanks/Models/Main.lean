import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.LengthBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Shtukas

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent Filter Grand Grand.Variety FormsAsCovers.Blur.True Models
open QuaternionForms hiding red ulim
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M)

def base (y : Bool) : Base (Op (ground 𝓖).k.lin) M.X.F M.X.F Q.F :=
  ⟨cond y Q.y Q.x, cond y Q.x Q.y, emb _ _, fun a => by cases y; exacts [((ofSquare Q.isSquare).comm a).symm, (ofSquare Q.isSquare).comm a],
    by cases y; exacts [letI x := Q.x; letI : Consts M.X.F Q.F := ⟨Q.y⟩; IsSquare.le (y := x) Q.isSquare_flip, Q.isSquare.le]⟩

theorem Models.plain (y) : (base Q y).Plain := ⟨rfl, by cases y; exacts [Q.isSquare.y_emb, Q.isSquare.x_emb]⟩

variable [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

structure IsDirect (y : Bool) (ν : ℝ) (τ : ℚ) (𝓢 : Graded (ℚ × ℚ) (Q.square mem).R) (Φ : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim) : Prop where
  le : 𝓢 ≤ (Q.square mem).graded
  comes : Comes M.X.tower (base Q y) (first y) ν τ 𝓢 Φ

def onto (y : Bool) (𝔞 : Set (ℚ × M.X.Lim)) : Set ((ℚ × ℚ) × (Q.square mem).R) := (fun p => (both y p.1 0, (Q.square mem).side y p.2)) '' 𝔞

variable {Q mem} {y : Bool} {ν ν' : ℝ} {τ τ' : ℚ} {a b a' b' : ℚ × ℚ} {𝓢 𝓢' : Graded (ℚ × ℚ) (Q.square mem).R} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim}
  {𝔞 : Set ((ℚ × ℚ) × (Q.square mem).R)} {f : (Q.square mem).R} {s : M.X.Lim} {𝓡 𝓡' : Graded ℚ M.X.Lim} {π π' : ℚ → ℚ → M.X.Lim → consts M.X.Lim}

theorem IsModel.flow (h : IsModel M.X ν τ 𝓡 π) (c : {c : ℚ // 0 < c}) (e : ∀ a b, ∀ s' ∈ 𝓡'.sec (b - a), ∃ s ∈ 𝓡.sec (c * b - c * a),
      UltraPower.map late (M.root c) s = s' ∧ UltraPower.map late (M.root c) (π (c * a) (c * b) s).1 = (π' a b s').1) :
    IsModel M.X (ν * c.1 ^ (2 * frank n - 2)) (τ / c) 𝓡' π' :=
  h.map (γ := fun _ => M.root c) (fun _ => (M.root_above c).2) (by simpa only [termwise_const] using e)

namespace Models

theorem first_add (y) (a b : ℚ × ℚ) : first y (a + b) = first y a + first y b := by cases y <;> rfl
theorem first_sub (y) (a b : ℚ × ℚ) : first y (a - b) = first y a - first y b := by cases y <;> rfl
theorem first_both (y a b) : first y (both y a b) = a := by cases y <;> rfl

variable (mem) in
theorem side_eq (y s) : (Q.square mem).side y s = UltraPower.map late (base Q y).y s := by cases y <;> rfl

theorem mem_onto {a b : ℚ} (y T) (m : s ∈ 𝓡.sec (b - a)) : (both y b T - both y a T, (Q.square mem).side y s) ∈ onto Q mem y 𝓡.all := ⟨(_, s), m, by cases y <;> simp⟩

theorem onto_subset (y) (le : 𝓡 ≤ sections M.X.Lim) : onto Q mem y 𝓡.all ⊆ (Q.square mem).graded.all := Set.image_subset_iff.2 fun q m => by
  have := Q.mem_sec₁ mem (le _ m)
  rw [Diagonal.Square.sec₁, ← Rat.cast_zero (α := ℝ)] at this
  cases y; exacts [this.2, this.1]

theorem deg_eq (a : ℚ × ℚ) : HodgeSquare.deg (a.1, a.2) = real ![a.1, a.2] := by ext i; fin_cases i <;> rfl

theorem graded_mem (m : f ∈ (Q.square mem).graded.sec a) : f ∈ Q.tower.𝒜 (real ![a.1, a.2]) := deg_eq a ▸ m.1

theorem graded_eq_zero (m : f ∈ (Q.square mem).graded.sec a) (l : first y a < 0) : f = 0 :=
  eq_zero_of_neg (X := Q.tower) (graded_mem m) (cond y 0 1) (by cases y <;> exact Rat.cast_lt_zero.2 l)

theorem keeps (y) (m : f ∈ (Q.square mem).graded.sec a) (t) : Keeps M.X.tower (base Q y) f t (first y a + t) := by
  have down := above_swap (X := M.X.tower) (x := Q.x) Q.isSquare Q.isSquare_flip
  cases y
  · have : f ∈ Q.tower.swap.𝒜 (real (![a.1, a.2] ∘ Fin.rev)) := fun t => by convert! graded_mem m (t ∘ Fin.rev) using 3
    exact @keeps_of_mem _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨Q.y⟩ _ Q.isSquare_flip down _ _ this t
  · exact keeps_of_mem Q.isSquare (X₂ := Q.tower) (Q.isSquare.above ..) (graded_mem m) t

theorem mixed {ι : Type} [Fintype ι] {z : ℕ → Q.F} {w : ι → ℕ → Q.F} {b : ι → ℚ × ℚ} {r} (y) (pos : 0 ≤ r)
    (l : (Q.square mem).G ((Q.square mem).im (.mk late z) (a.1, a.2)) (⨆ k, (Q.square mem).im (.mk late (w k)) ((b k).1, (b k).2)) ≤ .ofReal r) :
    Mixed M.X.tower (base Q y) r z (first y a, second y a) w fun k => (first y (b k), second y (b k)) := by
  change Rk (Q.tower.im _ (HodgeSquare.deg _)) (⨆ k, Q.tower.im _ (HodgeSquare.deg _)) ≤ _ at l
  simp only [deg_eq] at l
  cases y
  · exact mixed_swap (X₂ := Q.tower) (base Q false) Q.isSquare_flip (above_swap (X := M.X.tower) (x := Q.x) Q.isSquare Q.isSquare_flip) rfl pos l
  · exact mixed_of_Rk Q.isSquare (X₂ := Q.tower) (Q.isSquare.above ..) rfl (a := ![a.1, a.2]) (b := fun k => ![(b k).1, (b k).2]) pos l

theorem sends (y) (m : f ∈ (Q.square mem).graded.sec (b - a)) : Sends M.X.tower (base Q y) f (first y a, second y a) (first y b, second y b) := by
  rintro z rfl
  refine mixed (mem := mem) (b := fun _ => b) y le_rfl (((Q.square mem).G.eq_zero (le_iSup_of_le () ?_)).trans_le zero_le)
  rintro _ ⟨ξ, i, rfl⟩
  exact ⟨_, by simpa using! (Q.square mem).smul_mem m i, (congrArg (fun s : (Q.square mem).R => s • _) (map_one (UltraPower.mk late))).trans (one_smul ..)⟩

end Models

namespace IsDirect
variable (h : IsDirect Q mem y ν τ 𝓢 Φ)
include h

theorem extend (sub : 𝔞 ⊆ (Q.square mem).graded.all) (count : 𝔞.Countable) :
    ∃ Φ', IsDirect Q mem y ν τ (.closure (𝓢.all ∪ 𝔞 ∪ onto Q mem (!y) (sections M.X.Lim).all)) Φ' ∧ ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Φ' a b f = Φ a b f := by
  have all := Set.union_subset (Graded.le_iff.1 h.le) sub
  exact (h.comes.extend (𝔟 := onto Q mem (!y) (sections M.X.Lim).all) (first_add y) (fun _ m => graded_eq_zero (all m)) count (fun _ m => keeps y (sub m))
    (Set.forall_mem_image.2 fun q _ => by cases y <;> exact ⟨rfl, q.2, rfl⟩)).imp fun _ => .imp_left (.mk (Graded.closure_le.2 (Set.union_subset all (onto_subset _ le_rfl))))

theorem mono (le : 𝓢' ≤ 𝓢) : IsDirect Q mem y ν τ 𝓢' Φ := ⟨le.trans h.le, h.comes.congr le fun _ _ _ _ => rfl⟩

theorem zero (m : f ∈ 𝓢.sec (b - a)) (l : τ < first y a ∨ τ < first y b) : Φ a b f = 0 := h.comes.zero m l

theorem truncate (l : τ' ≤ τ) : IsDirect Q mem y ν τ' 𝓢 fun a b f => if first y b ≤ τ' then Φ a b f else 0 :=
  ⟨h.le, h.comes.truncate (fun m l => graded_eq_zero (h.le _ m) ((first_sub ..).trans_lt (sub_neg.2 l))) l⟩

theorem isRep : IsRep 𝓢 Φ := h.comes.isRep fun m l => graded_eq_zero (h.le _ m) ((first_sub ..).trans_lt (sub_neg.2 l))

theorem mem_sec (m : f ∈ 𝓢.sec (b - a)) : Φ a b f ∈ (sections M.X.Lim).sec (second y b - second y a) := by
  by_cases! l : τ < first y a ∨ τ < first y b
  · exact h.zero m l ▸ zero_mem _
  refine M.X.tower.mem_of_rat fun e _ => (h.comes.im_le (plain Q y) m l.1 l.2 (s := e ()) (t := second y b - second y a + e ()) ?_).trans_eq
    (congrArg _ (funext fun _ => Rat.cast_add ..))
  convert sends y (a := both y (first y a) (e ())) (b := both y (first y b) (second y b - second y a + e ())) (f := f)
    (by convert h.le _ m using 2; cases y <;> ext <;> simp) using 1 <;> cases y <;> rfl

theorem shift (m : f ∈ 𝓢.sec (b - a)) (m' : f ∈ 𝓢.sec (b' - a')) (e : first y a = first y a') (e' : first y b = first y b') : Φ a b f = Φ a' b' f :=
  h.comes.shift m m' e e'

theorem rank (l : first y a ≤ τ) : ‖Φ a a 1‖ = ν * max (first y a : ℝ) 0 ^ (2 * frank n - 2) :=
  let ⟨_, e, k, _⟩ := h.comes.exists_one a; (congrArg norm e).trans ((norm_hom ..).trans (k l))

theorem one_eq (a) : ∃ e ∈ consts M.X.Lim, Φ a a 1 = od e := let ⟨c, e, _⟩ := h.comes.exists_one a; ⟨_, ⟨c, rfl⟩, e⟩

theorem other (m : (Q.square mem).side (!y) s ∈ 𝓢.sec (b - a)) (e : first y a = first y b) : Φ a b ((Q.square mem).side (!y) s) = ev s * Φ a a 1 := by
  obtain ⟨c, eq, -, k⟩ := h.comes.exists_one a
  cases y <;> exact (k (ζ := s) m e).trans (congrArg _ eq.symm)

theorem copy (g : 𝔖) (m : f ∈ 𝓢.sec (b - a)) (m' : g • f ∈ 𝓢.sec (b - a)) : Φ a b (g • f) = GaussianFoundations.TestsBoundedBy.spare g • Φ a b f := h.comes.copy g m m'

theorem exists_model (le : 𝓡 ≤ sections M.X.Lim) (sub : onto Q mem y 𝓡.all ⊆ 𝓢.all) :
    ∃ π, IsModel M.X ν τ 𝓡 π ∧ ∀ a b T, ∀ s ∈ 𝓡.sec (b - a), Φ (both y a T) (both y b T) ((Q.square mem).side y s) = π a b s := by
  have inside {a b s} (T) (m : s ∈ 𝓡.sec (b - a)) : (Q.square mem).side y s ∈ 𝓢.sec (both y b T - both y a T) := sub (mem_onto y T m)
  have (a b s) (m : s ∈ 𝓡.sec (b - a)) : ∃ c, Φ (both y a 0) (both y b 0) ((Q.square mem).side y s) = UltraPower.map late (base Q y).k c := by
    by_cases! l : τ < a ∨ τ < b
    · exact ⟨0, (h.zero (inside 0 m) (by simpa only [first_both])).trans (map_zero _).symm⟩
    obtain ⟨j, ⟨good, P, e, x, g⟩, k⟩ := (((eventually_good M.X.tower (base Q y) h.comes.pos).and h.comes.frames).and ((keeps_self (le _ m)).eventually h.comes.pos)).exists
    replace g := g (inside 0 m); rw [first_both, first_both] at g
    exact (k x l.1 l.2).imp fun c k => good.unique x (g l.1 l.2) (side_eq mem y s ▸ (base Q y).ascend k) l.1 l.2
  choose! π eq using this
  refine ⟨fun a b s => (value M.X).symm (π a b s), ⟨le, ?_⟩, fun a b T s m =>
    (h.shift (inside T m) (inside 0 m) (by simp only [first_both]) (by simp only [first_both])).trans (eq a b s m)⟩
  simp only [RingEquiv.apply_symm_apply]
  refine ⟨h.comes.pos, fun m l => (map_eq_zero_iff _ (OpHom.injective _)).1 ((eq _ _ _ m).symm.trans (h.zero (inside 0 m) (by simpa only [first_both] using! l))), ?_⟩
  filter_upwards [h.comes.frames, eventually_fine M.X.tower h.comes.pos] with j ⟨P, e, x, g⟩ fine
  refine ⟨P, e, x, fun a b s m la lb => (base Q y).descend fine (x a la).share ?_⟩
  replace g := g (inside 0 m); rw [first_both, first_both] at g
  exact side_eq (Q := Q) mem y s ▸ eq a b s m ▸ g la lb

theorem lies : ∃ T : Set Site, T.Countable ∧ ∀ ⦃a b f S⦄, f ∈ 𝓢.sec (b - a) → Lies S f → Lies (even '' S ∪ odd '' T) (Φ a b f) := h.comes.lies

theorem corner : ∃ T : Set Site, T.Countable ∧ ∀ p ∈ consts M.X.Lim, p * p = p → p ≠ 0 → Lies Tᶜ p →
    IsDirect Q mem y (‖p‖ * ν) τ 𝓢 (fun a b f => od p * Φ a b f) ∧ ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Commute (od p) (Φ a b f) := by
  refine h.comes.corner.imp fun T => .imp_right fun k p c idem ne off => ?_
  obtain ⟨q, rfl⟩ : ∃ q, UltraPower.map late (base Q y).k q = p := c
  rw [OpHom.rank_map]
  exact (k q (OpHom.injective _ ((map_mul ..).trans idem)) (fun e => ne (by rw [e, map_zero])) ((OpHom.lies_iff _).1 off)).imp_left (.mk h.le)

theorem len {Ω : Type} [Finite Ω] {Gen Rel : Set ((ℚ × ℚ) × (Ω → (Q.square mem).R))} (m : ∀ p ∈ Gen ∪ Rel, ∀ ω, p.2 ω ∈ 𝓢.sec p.1) (l : first y a ≤ τ) :
    M.X.geometry.G (spanOf (fun t : ℚ => M.X.geometry.Γ t) (push y Φ a Gen) (second y a)) (spanOf (fun t : ℚ => M.X.geometry.Γ t) (push y Φ a Rel) (second y a)) =
      .ofReal (ν / M.X.tower.v) *
        (Q.square mem).G (spanOf (fun D : ℚ × ℚ => (Q.square mem).Γ (D.1, D.2)) Gen a) (spanOf (fun D : ℚ × ℚ => (Q.square mem).Γ (D.1, D.2)) Rel a) := by
  obtain ⟨Φ', k, same⟩ := h.extend (Set.empty_subset _) Set.countable_empty
  let N := (ofSpace M.X.Lim fun t : ℚ => M.X.geometry.Γ t).pull (second y) Φ'
  have span {F} (sub : F ⊆ Gen ∪ Rel) : spanOf (fun t : ℚ => M.X.geometry.Γ t) (push y Φ a F) (second y a) = N.span F a := iSup_image.trans <| biSup_congr fun p i => by
    simp only [← fun ω => same (a - p.1) a _ (by simpa using m p (sub i) ω)]; cases y <;> rfl
  have v := M.X.tower.v_pos; have pν := h.comes.pos
  have total : (Q.square mem).G ((ofSpace (Q.square mem).R fun D : ℚ × ℚ => (Q.square mem).Γ (D.1, D.2)).part a) ⊥ =
      .ofReal (M.X.tower.v * M.X.tower.v * (max (first y a : ℝ) 0 ^ (2 * frank n - 2) * max (second y a : ℝ) 0 ^ (2 * frank n - 2))) :=
    (congrArg (Rk · ⊥) (Q.tower.im_one _)).trans ((Q.tower.Rk_Γ _).trans (congrArg _ (congrArg _ ((Fin.prod_univ_two _).trans (by cases y; exacts [mul_comm .., rfl])))))
  rw [span Set.subset_union_left, span Set.subset_union_right]
  refine (one_mul _).symm.trans <| len_eq (N := N) (N' := ofSpace (Q.square mem).R fun D : ℚ × ℚ => (Q.square mem).Γ (D.1, D.2)) ((over_Γ le_rfl).pull ⟨k.isRep, k.mem_sec⟩)
    (over_ofSpace fun a b _ m _ i => by simpa using (Q.square mem).smul_mem (k.le _ m) i)
    (fun Ω _ _ _ Z f => (Models.exists_units (((Q.square mem).side (!y)).comp (UltraPower.map late (base Q y).k)) Ω Z f).imp fun E => .imp_right fun h i j =>
      (h i j).imp_left fun ⟨c, e⟩ => Graded.subset_closure (a := (0, _)) (.inr ⟨(0, ((value M.X).symm c).1),
        show _ ∈ sec M.X.Lim (0 : ℚ) from Rat.cast_zero (α := ℝ) ▸ const_mem ((value M.X).symm c).2, Prod.ext (by cases y <;> rfl) e⟩))
    (fun ι _ q m => ?_) ?_ (by rw [total]; finiteness) fun p i ω => Graded.subset_closure (a := (_, _)) (.inl (.inl (m p i ω)))
  · obtain ⟨z, D, rfl⟩ : ∃ (z : Option ι → ℕ → Q.F) (D : _ → ℚ × ℚ), (fun i => (D i, UltraPower.mk late (z i))) = q :=
      ⟨_, (q · |>.1), funext fun i => Prod.ext rfl (UltraPower.mk_surjective late (q i).2).choose_spec⟩
    have low (y i) : first y (a - D i) ≤ first y a := by rw [first_sub]; linarith [not_lt.1 (mt (graded_eq_zero (y := y) (k.le _ (m i).1)) (m i).2)]
    replace m (i) := Graded.mem_sub (m i).1 a
    obtain ⟨ν', pν', small⟩ := exists_pos_mul_lt one_pos (((max (second y a) 0 : ℚ) : ℝ) ^ (2 * frank n - 2))
    obtain ⟨π, model⟩ := ModuleRanks.exists_model (X := M.X) pν' (le_max_right (second y a) 0) (by linarith)
      (𝔞 := .range fun i => (second y a - second y (a - D i), Φ' (a - D i) a (.mk late (z i)))) (Set.range_subset_iff.2 fun i => k.mem_sec (m i)) (Set.countable_range _)
    obtain ⟨r, pr, len⟩ : ∃ r ≥ 0, (Q.square mem).G ((Q.square mem).im (.mk late (z none)) ((a - D none).1, (a - D none).2))
        (⨆ i : ι, (Q.square mem).im (.mk late (z i)) ((a - D i).1, (a - D i).2)) = .ofReal r :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ((Q.square mem).finite _) (((Q.square mem).G.anti_right (by simp)).trans ((Q.square mem).G.map_le _ _ ⊥)))).symm⟩
    refine le_of_le_of_eq ?_ (congrArg _ len.symm)
    rw [one_mul, ← ENNReal.mul_le_mul_iff_right (a := .ofReal (ν' / M.X.tower.v)) (by positivity) ENNReal.ofReal_ne_top]
    refine (model.len_le (s := fun i => Φ' (a - D i) a (.mk late (z i))) (a := fun i => second y (a - D i)) (fun i => Graded.subset_closure (a := (_, _)) (.inl ⟨i, rfl⟩)) (le_max_left ..)
      (k.comes.exists_eq (plain Q y) model.comes (z := z) (a := (a - D ·)) (s := fun i => second y (a - D i)) m (fun i => Graded.subset_closure (a := (_, _)) (.inl ⟨i, rfl⟩))
        (fun i => ⟨(low y i).trans l, le_max_of_le_left (by have := low (!y) i; cases y <;> exact this)⟩) ⟨l, le_max_left ..⟩ (fun i => sends y (k.le _ (m i))) (mixed y pr len.le))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · obtain ⟨e, c, eq⟩ := k.one_eq a
    replace c : Φ' a a 1 ∈ consts M.X.Lim := eq ▸ CField.smul_const _ c
    have := M.X.geometry.len_const c (second y a)
    rw [k.rank l, Space.len, Space.len, Models.len_Γ, ENNReal.toReal_ofReal (by positivity)] at this
    rw [one_mul, total, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_toReal (M.X.geometry.ne_top (M.X.geometry.im_le (const_mem c) _))).symm.trans (congrArg _ (this.trans (by field_simp)))

theorem unique (h' : IsDirect Q mem y ν τ 𝓢 Φ') : ∃ k : ℚ → (consts M.X.Lim)ˣ, Conjugates 𝓢.all (k <| first y ·) Φ Φ' :=
  let ⟨k, e⟩ := h.comes.unique h'.comes; ⟨(units M.X <| k ·), e⟩

theorem conj {k : ℚ → (consts M.X.Lim)ˣ} (e : Conjugates 𝓢.all (k <| first y ·) Φ Φ') : IsDirect Q mem y ν τ 𝓢 Φ' := by
  obtain ⟨k, rfl⟩ := (units M.X).surjective.comp_left k
  exact ⟨h.le, h.comes.conj k e⟩

theorem map (g : ℕ → 𝔾 × 𝔾) (le : 𝓢' ≤ (Q.square mem).graded) (e : ∀ a b, ∀ f' ∈ 𝓢'.sec (b - a), ∃ f ∈ 𝓢.sec (b - a),
    termwise (Q.hom <| g ·) f = f' ∧ termwise (fun m => M.acts.hom (cond y (g m).2 (g m).1)) (Φ a b f) = Φ' a b f') : IsDirect Q mem y ν τ 𝓢' Φ' := by
  have auto (g) : IsAuto _ (M.acts.hom g) := ⟨⟨.id _, M.acts.const g⟩, (M.acts.hom g⁻¹).toRingHom, .id _, M.acts.const _, fun s =>
    (M.acts.mul ..).symm.trans (by rw [inv_mul_cancel, M.acts.one])⟩
  have := h.comes.map (𝓢' := 𝓢') (Φ' := Φ') (fun m => M.acts.above (cond y (g m).1 (g m).2) (auto _)) (φ := (Q.hom <| g ·)) (ψ := fun m => M.acts.hom (cond y (g m).2 (g m).1))
    (fun _ => by cases y; exacts [Q.hom_x _, Q.hom_y _]) (fun _ => by cases y; exacts [Q.hom_y _, Q.hom_x _])
    fun a b f' m => let ⟨f, m, k⟩ := e a b f' m; ⟨a, b, f, m, (one_mul _).symm, (one_mul _).symm, k⟩
  rw [Rat.cast_one, one_pow, mul_one, div_one] at this; exact ⟨le, this⟩

theorem fastSubsequence (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable) : ∀ᶠ j in Steady.fast, ∀ 𝓢' Φ', IsDirect Q mem y ν τ 𝓢' Φ' → Prod.map id (Steady.fastSubsequence j) '' 𝔞 ⊆ 𝓢'.all →
    ∃ k : ℚ → (consts M.X.Lim)ˣ, Conjugates 𝔞 (k <| first y ·) (fun a b f => Steady.fastSubsequence j (Φ a b f)) fun a b f => Φ' a b (Steady.fastSubsequence j f) :=
  (h.comes.fastSubsequence sub count).mono fun _ k _ _ h' m => let ⟨k, e⟩ := k _ _ h'.comes m; ⟨(units M.X <| k ·), e⟩

end IsDirect

theorem IsModel.exists_direct (h : IsModel M.X ν τ 𝓡 π) (y) (sub : 𝔞 ⊆ (Q.square mem).graded.all) (count : 𝔞.Countable) :
    ∃ Φ, IsDirect Q mem y ν τ (.closure (onto Q mem y 𝓡.all ∪ 𝔞 ∪ onto Q mem (!y) (sections M.X.Lim).all)) Φ ∧
      ∀ a b T, ∀ s ∈ 𝓡.sec (b - a), Φ (both y a T) (both y b T) ((Q.square mem).side y s) = π a b s := by
  obtain ⟨j, good, P, e, x, g⟩ := ((eventually_good M.X.tower (base Q y) h.comes.pos).and h.comes.frames).exists
  replace g {a b s} (m : s ∈ 𝓡.sec (b - a)) (la : a ≤ τ) (lb : b ≤ τ) :
      (base Q y).Carries (level M.X.tower ν j) P e a b ((Q.square mem).side y s) (π a b s).1 := by
    rw [side_eq (Q := Q) mem y s, coe_eq]; exact (base Q y).ascend (g m la lb)
  obtain ⟨Φ, k, g'⟩ := good.exists_comes (𝔞 := onto Q mem y 𝓡.all) x (first_add y) (fun _ m => graded_eq_zero (onto_subset y h.le m)) <| by
    rintro a b _ ⟨q, m, eq⟩ la lb
    obtain ⟨deg, rfl⟩ := Prod.mk.inj eq
    exact ⟨_, g (by rwa [← first_sub, ← deg, first_both]) la lb⟩
  replace k : IsDirect Q mem y ν τ _ Φ := ⟨Graded.closure_le.2 (onto_subset y h.le), k⟩
  refine (k.extend sub count).imp fun Φ' ⟨k', same⟩ => ⟨k'.mono (Graded.closure_mono (by gcongr; exact Graded.subset_closure)), fun a b T s m => ?_⟩
  have i := Graded.subset_closure (mem_onto (Q := Q) (mem := mem) y T m)
  refine (same _ _ _ i).trans ?_
  by_cases! l : τ < a ∨ τ < b
  · rw [h.zero m l]; exact k.zero i (by simpa only [first_both])
  replace g' := g' i; rw [first_both, first_both] at g'
  exact good.unique x (g' l.1 l.2) (g m l.1 l.2) l.1 l.2

theorem exists_direct (y) (pos : 0 < ν) (pτ : 0 ≤ τ) (small : ν * τ ^ (2 * frank n - 2) < 1) (sub : 𝔞 ⊆ (Q.square mem).graded.all) (count : 𝔞.Countable) :
    ∃ Φ, IsDirect Q mem y ν τ (.closure (𝔞 ∪ onto Q mem (!y) (sections M.X.Lim).all)) Φ :=
  let ⟨_, h⟩ := exists_model (X := M.X) pos pτ small (Set.empty_subset _) Set.countable_empty
  (h.exists_direct y sub count).imp fun _ k => k.1.mono (Graded.closure_mono (Set.union_subset_union_left _ Set.subset_union_right))

theorem IsDirect.mirror (h : IsDirect Q mem true ν τ 𝓢 Φ) (h' : IsDirect Q mem false ν' τ' 𝓢 Φ') (k : IsModel M.X ν' τ' 𝓡 π) (k' : IsModel M.X ν τ 𝓡' π')
    (m : ∀ a b, ∀ f ∈ 𝓢.sec (b - a), Φ a b f ∈ 𝓡.sec (b.2 - a.2) ∧ Φ' a b f ∈ 𝓡'.sec (b.1 - a.1)) (sub : 𝔞 ⊆ 𝓢.all) (count : 𝔞.Countable) :
    ∃ u : ℚ × ℚ → (consts M.X.Lim)ˣ, (∀ a, Lies (Set.range fun s => even (even s))ᶜ (u a).1.1) ∧
      ∀ ⦃a b f⦄, (b - a, f) ∈ 𝔞 → (u b).1 * π a.2 b.2 (Φ a b f) = π' a.1 b.1 (Φ' a b f) * (u a).1 := by
  obtain ⟨u, off, eq⟩ := Comes.mirror h.comes h'.comes (plain Q true) (plain Q false) rfl rfl k.comes k'.comes m sub count fun _ _ _ m => sends true (h.le _ m)
  refine ⟨(units M.X <| u ·), fun a => (OpHom.lies_iff _).2 (off a), fun a b f i => ?_⟩
  obtain ⟨x, x'⟩ := m a b f (sub i)
  by_cases! l : τ < a.1 ∨ τ < b.1
  · rw [k'.zero x' l, h.zero (sub i) l, k.isRep.zero, mul_zero, zero_mul]
  by_cases! l' : τ' < a.2 ∨ τ' < b.2
  · rw [k.zero x l', h'.zero (sub i) l', k'.isRep.zero, mul_zero, zero_mul]
  simpa only [map_mul, RingEquiv.symm_apply_apply] using! congrArg (value M.X).symm (eq i ⟨l.1, l'.1⟩ ⟨l.2, l'.2⟩)

end FormsAsCovers.Blur.ModuleRanks
