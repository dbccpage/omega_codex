import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.GlobalSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Planes.Surface
open Finset Matrix
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ}
  {ι J : Type} [Fintype ι] [Fintype J] {P Q : Submodule ℚ ℂ} {N : Numbers ι} {X : Surface τ ι P Q} {S : Stage R H τ N Q} {i : Fin N.n}

variable (X J) in
structure Divisor (L : Bundle τ ι) where
  kind : J → Kind
  b : J → ℂ
  n : J → ℤ
  valid (j) : Valid X.q (kind j)
  level (j) : X.Level (b j) (n j)
  ne_zero (j) : n j ≠ 0
  inj (j k) : (n j).natAbs = (n k).natAbs → j = k
  sum_eq : X.twist + ofBundle X.q X.p.x L = X.small + ∑ j, ofLine (kind j) (b j)

namespace Divisor
variable {W : S.Piece P i} (D : Divisor J X W.slope) {κ : Kind} {b : ℂ} {Φ : ℂ × ℂ → N.Idx → H} {w : ℂ × ℂ}

def divide (w : ℂ × ℂ) : (ℂ × ℂ → N.Idx → H) →ₗ[R] N.Idx → H :=
  (W.slope.θ (place X.q X.p.x w) / ∏ j, equation τ X.q (D.kind j) (D.b j) w) • (W.π (place X.q X.p.x w) ∘ₗ .proj w)

theorem prod_ne_zero (m : w.1 ∈ P) (n : w.2 ∈ P) : ∏ j, equation τ X.q (D.kind j) (D.b j) w ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ => sigma_ne_zero fun e => D.ne_zero j <| (D.level j).eq_zero <|
    (P.sub_mem_iff_right (by cases D.kind j <;> simp [offset, m, n, sub_mem])).1 (X.mem_of_period e)

theorem mem_point (m : w.1 ∈ P) (n : w.2 ∈ P) (z : D.divide w Φ = 0) : Φ ∈ X.point (S.U i.castSucc) w :=
  (W.ker_π (over_place X.fits.x m n)).le ((smul_eq_zero.1 z).resolve_left (div_ne_zero (W.slope.ne_zero _) (D.prod_ne_zero m n)))

theorem deg_eq (κ) : deg κ X.twist.1 + deg κ (ofBundle X.q X.p.x W.slope).1 = deg κ X.small.1 + deg κ (∑ j, ofLine (D.kind j) (D.b j)).1 := by
  simp only [← deg_add, ← Prod.fst_add, D.sum_eq]

theorem tw_eq (κ b) : tw κ b X.twist + tw κ b (ofBundle X.q X.p.x W.slope) = tw κ b X.small + tw κ b (∑ j, ofLine (D.kind j) (D.b j)) := by
  simp only [← map_add, D.sum_eq]

theorem automorphic (h : X.Twisted Φ) (v : Valid X.q κ) (b) :
    Automorphic (τ (flavour X.q κ)) (deg κ X.small.1) (tw κ b X.small) fun y => D.divide (pt κ b y) Φ := by
  have : Automorphic (τ (flavour X.q κ)) (deg κ X.twist.1) (tw κ b X.twist) fun y => W.π (place X.q X.p.x (pt κ b y)) (Φ (pt κ b y)) := fun p y => by
    refine (congrArg₂ DFunLike.coe (W.π_eq fun f j => ?_) (h κ v b p y)).trans (LinearMap.map_smul_of_tower ..)
    by_cases e : f = flavour X.q κ <;> simp [← base_add v, along, e, mul_add, int_mul_mem_periods]
  exact (((automorphic_bundle X.p.x W.slope v b).div (prod_mem_sections univ (fun j => equation_mem (D.valid j) (D.b j)) κ v b).2).smul this).cast
    (by linear_combination D.deg_eq κ) (by linear_combination D.tw_eq κ b)

theorem mem (h : Φ ∈ X.onAll (S.U i.succ)) (v : Valid X.q κ) (m : b ∈ X.p.lines)
    (z : ∀ j, D.kind j ≠ κ → Φ ∈ X.point (S.U i.castSucc) (pt κ b (cross κ b (D.kind j) (D.b j)))) :
    (fun y => D.divide (pt κ b y) Φ) ∈ W.Γ (flavour X.q κ) (base X.q X.p.x κ b) (dir X.q κ) (deg κ X.small.1) (tw κ b X.small) := by
  have p : b ∈ P := X.fits.lines m
  have lv (j : {j // D.kind j ≠ κ}) := (X.level_zero p).cross (D.level j) κ (D.kind j)
  have ab (j : {j // D.kind j ≠ κ}) : (cross κ 0 (D.kind j) (D.n j)).natAbs = (D.n j).natAbs := by
    have := j.2; revert this; cases D.kind j <;> cases κ <;> simp [cross]
  have cd : deg κ (∑ j, ofLine (D.kind j) (D.b j)).1 = Fintype.card {j // D.kind j ≠ κ} := by
    rw [Fintype.card_subtype, natCast_card_filter, Prod.fst_sum]
    exact (map_sum (AddMonoidHom.mk' (deg (G := ℤ) κ) deg_add) ..).trans (sum_congr rfl fun j _ => by cases D.kind j <;> cases κ <;> rfl)
  have := W.mem (d := deg κ X.small.1) (c := tw κ b X.small) (σ := fun y => Φ (pt κ b y)) (over_base (q := X.q) (κ := κ) X.fits.x p)
    (X.apart_of_level lv (fun j k e => Subtype.ext (D.inj _ _ (by simp only [← ab, e]))) _)
    (fun j => ⟨(lv j).mem, fun e => D.ne_zero j (by simpa [(lv j).eq_zero e] using (ab j).symm)⟩) (X.ne_zero v)
    (Sec.cast (prod_mem_sections univ (fun j => equation_mem (D.valid j) (D.b j)) κ v b) cd rfl)
    (Function.ne_iff.2 ⟨0, D.prod_ne_zero (by cases κ <;> simp [pt, p]) (by cases κ <;> simp [pt, p])⟩)
    (fun j => prod_eq_zero (mem_univ j.1) (by simp [equation, offset_cross j.2])) ?_ fun j => by rw [base_add v]; exact z j j.2
  · simp only [base_add v] at this; exact this
  convert (mem_on v).1 (onAll_le (mem_union_left _ m) h) using 2
  · rw [deg_ofBundle X.p.x _ v, ← cd]; linear_combination -D.deg_eq κ
  · rw [tw_ofBundle _ _ v]; linear_combination -D.tw_eq κ b

theorem onPlane (t : X.Twisted Φ) (h : Φ ∈ X.onAll (S.U i.succ))
    (z : ∀ κ, Valid X.q κ → ∀ b ∈ X.p.lines, ∀ j, D.kind j ≠ κ → Φ ∈ X.point (S.U i.castSucc) (pt κ b (cross κ b (D.kind j) (D.b j)))) :
    W.OnPlane X.q.s X.q.t X.p fun y z => D.divide (y, z) Φ := by
  have k (κ v b m) := D.mem h v m (z κ v b m)
  refine ⟨fun b => ?_, fun b => ?_, fun b m => ?_, fun b m => ?_, fun e b m => ?_⟩
  · exact (D.automorphic t (valid_row _) b).cast (by simp [deg, small]) (by simp [tw, small])
  · exact (D.automorphic t (valid_col _) b).cast (by simp [deg, small]) (by simp [tw, small])
  · simpa [deg, tw, small, pt, flavour, dir, base] using k .row nofun b m
  · simpa [deg, tw, small, pt, flavour, dir, base] using k .col nofun b m
  · simpa [deg, tw, small, pt, flavour, dir, base] using k .diag (fun _ => e) b m

end Divisor

theorem exists_divisor (W : S.Piece P i) (n : Kind → ℕ) (v : ∀ κ, n κ ≠ 0 → Valid X.q κ)
    (e : X.total W.slope = three (#X.p.Z + n .row + 1 : ℤ) (#X.p.Y + n .col + 1) (n .diag)) :
    ∃ D : Divisor ((Σ κ, Fin (n κ)) ⊕ Bool) X W.slope, ∀ j, D.kind (.inl j) = j.1 ∧ D.b (.inl j) = level j.1 j.2 * X.α := by
  choose s hs using fun κ => show 5 ∣ ∑ j : Fin (n κ), level κ j from dvd_sum fun j _ => dvd_mul_right ..
  have p (f s) : lineTwist (W.slope.M f) (W.slope.c f) (X.p.x f) s ∈ P :=
    sum_mem fun j _ => int_mul_mem _ (by simpa [W.c_eq] using sum_mem fun k _ => int_mul_mem _ (X.fits.x f k))
  let B := ofBundle X.q X.p.x W.slope
  let u (β : Bool) := if β then 1 - 5 * (s .col + s .diag) else 2 - 5 * (s .row - s .diag)
  refine ⟨⟨Sum.elim (·.1) (if · then .col else .row), Sum.elim (fun j => level j.1 j.2 * X.α) fun β => u β * X.α - if β then B.2.1 else B.2.2,
    Sum.elim (fun j => level j.1 j.2) u, Sum.rec (fun j => v _ j.2.pos.ne') (by simp), Sum.rec (fun _ => X.level_mul _) (by simp [Level, B, ofBundle, p]),
    ?_, ?_, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rintro (⟨_ | _ | _, j⟩ | _ | _) <;> simp [level, u] <;> omega
  · rintro (⟨_ | _ | _, j⟩ | _ | _) (⟨_ | _ | _, k⟩ | _ | _) <;> simp [level, u] <;> omega
  have this (κ) : ∑ j : Fin (n κ), (level κ j : ℂ) = 5 * s κ := mod_cast hs κ
  refine Prod.ext (e.trans (funext fun κ => ?_)) (Prod.ext ?_ ?_)
  · cases κ <;> simp [Fintype.sum_sigma, sum_kind, Prod.fst_sum, ofLine, small, add_assoc]
  all_goals simp [Fintype.sum_sigma, sum_kind, Prod.fst_sum, Prod.snd_sum, ofLine, twist, ← sum_mul, this, u, B]; ring

theorem cost_excess_grid_le (W : S.Piece P i) {K : Submodule R (ℂ × ℂ → N.Idx → H)} [FinDim K] (t : ∀ Φ ∈ K, X.Twisted Φ) (l : K ≤ X.onAll (S.U i.succ))
    (n : Kind → ℕ) (hn : ∀ κ, n κ ≠ 0 → Valid X.q κ ∧ K ≤ (X.new κ (n κ)).inf (X.on (S.U i.castSucc) κ))
    (e : X.total W.slope = three (#X.p.Z + n .row + 1 : ℤ) (#X.p.Y + n .col + 1) (n .diag)) :
    excess K (⨅ w : X.p.Y × X.p.Z, X.point (S.U i.castSucc) (w.1, w.2)) ≤ 6 * X.T * N.r i + W.count X.q.s X.q.t X.p := by
  obtain ⟨D, d⟩ := exists_divisor W n (fun κ h => (hn κ h).1) e
  have r := N.r_nonneg i
  have := finMod S
  let A := ⨅ z : Kind × Bool × X.p.lines, ⨅ _ : Valid X.q z.1,
    X.point (S.U i.castSucc) (pt z.1 z.2.2 (cross z.1 z.2.2 (D.kind (.inr z.2.1)) (D.b (.inr z.2.1))))
  grw [excess_triangle K (K ⊓ A), excess_inf_left]
  refine add_le_add ?_ ?_
  · grw [excess_iInf_le, sum_le_card_nsmul _ _ (N.r i), ← X.fits.card]
    · simp [show Fintype.card Kind = 3 from rfl]; linarith
    rintro ⟨κ, β, b, m⟩ -
    by_cases v : Valid X.q κ
    swap
    · simpa [v]
    have p := X.level_zero (X.fits.lines m)
    have c := (p.cross (D.level (.inr β)) κ (D.kind (.inr β))).mem
    rw [iInf_pos v]
    refine cost_excess_point_le₂ (l.trans ((onAll_le (mem_union_left _ m)).trans (on_le_point v ?_))) (over_place (fun f j => X.room.le (X.fits.x f j)) ?_ ?_) <;>
      cases κ <;> simp [pt, offset, c, p.mem, add_mem]
  let ev := LinearMap.pi fun w : X.p.Y × X.p.Z => D.divide (w.1, w.2)
  refine (excess_mono (D := LinearMap.ker ev) le_rfl (le_iInf fun w Φ z =>
    D.mem_point (X.fits.lines (X.p.Y_subset w.1.2)) (X.fits.lines (X.p.Z_subset w.2.2)) (congrFun z w))).trans ((excess_ker ..).trans_le (realDim_mono ?_))
  rintro _ ⟨Φ, ⟨k, a⟩, rfl⟩
  refine Submodule.subset_span ⟨_, D.onPlane (t Φ k) (l k) ?_, rfl⟩
  rintro κ v b m (j | β) ne
  · refine on_le_point (D.valid _) (offset_cross ne) ?_
    rw [(d j).1, (d j).2]
    exact inf_le (f := X.on _ _) (X.mem_new j.2) ((hn j.1 j.2.pos.ne').2 k)
  · exact (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 a (κ, β, ⟨b, m⟩)) v
