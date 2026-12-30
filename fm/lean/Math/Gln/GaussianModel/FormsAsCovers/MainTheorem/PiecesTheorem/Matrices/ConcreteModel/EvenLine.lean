import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.StandardLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SolutionSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Sheaf

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound
open Free (act act_act)

theorem eq_mul_of_mid {g : ℝ → ℝ} (z : g 0 = 0) (pos : ∀ x ≥ 0, 0 ≤ g x) (h : ∀ x ≥ 0, ∀ t > 0, g x + g (x + t + t) = 2 * g (x + t)) {x} (p : 0 ≤ x) : g x = x * g 1 := by
  have mid {x y} (p : 0 ≤ x) (l : x ≤ y) : g x + g y = 2 * g ((x + y) / 2) := by
    obtain rfl | l := l.eq_or_lt
    exacts [by simp [two_mul], by convert h x p _ (half_pos (sub_pos.2 l)) using 3 <;> ring]
  have add {x y} (p : 0 ≤ x) (q : 0 ≤ y) : g (x + y) = g x + g y := by
    have e := mid le_rfl (add_nonneg p q)
    rw [z, zero_add, zero_add] at e
    exact e.trans ((le_total x y).elim (mid p · |>.symm) fun l => by rw [add_comm (g x), mid q l, add_comm])
  have mul (n : ℕ) {x} (p : 0 ≤ x) : g (n * x) = n * g x := by induction n <;> simp [add_mul, mul_nonneg, *]
  have mono {x y} (p : 0 ≤ x) (l : x ≤ y) : g x ≤ g y := by linarith [pos _ (sub_nonneg.2 l), add_sub_cancel x y ▸ add p (sub_nonneg.2 l)]
  by_contra ne
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_pos.2 (sub_ne_zero.2 ne)) (g 1)
  have a := Nat.floor_le (mul_nonneg n.cast_nonneg p)
  have b := (Nat.lt_floor_add_one (n * x)).le
  have u := mono (Nat.cast_nonneg _) a; have v := mono (by positivity) b
  have e := mul ⌊n * x⌋₊ zero_le_one
  rw [_root_.mul_one] at e; rw [add (Nat.cast_nonneg _) zero_le_one] at v; rw [mul n p, e] at u v; rw [nsmul_eq_mul] at l
  have := pos 1 zero_le_one
  cases abs_cases (g x - x * g 1) <;> nlinarith

variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} {u v : ℝ × ℝ} {r : ℝ}

structure HasSectionRanks (E : Y.Sheaf H) (r : ℝ) : Prop where
  size {a : Deg H} : IsConvex a.1 → dim E.M a = r * X.vol a
  mem {a b : Deg H} {s : Y.Ring} : IsConvex a.1 → IsConvex (b - a).1 → s ∈ Y.all.sec ↑(b - a) → Model.reach E.M a b s ∈ Set.Icc (‖Y.fn s‖ * dim E.M a) (‖Y.fn s‖ * dim E.M b)

theorem HasSectionRanks.of_iso {E V : Y.Sheaf H} (h : HasSectionRanks E r) (f : E.M ⟶ V.M) (iso : ∀ a : Deg H, IsConvex a.1 → CategoryTheory.IsIso (f.app a)) : HasSectionRanks V r := by
  have e {a : Deg H} (c : IsConvex a.1) : dim V.M a = dim E.M a := by
    have k := reach_of_iso f (iso a c) (iso a c) (Y.const 1)
    rw [(E.plain.isOver a).reach_const, (V.plain.isOver a).reach_const, map_one, norm_one] at k; linarith
  refine ⟨fun c => (e c).trans (h.size c), fun {a b s} c k m => ?_⟩
  have l : IsConvex b.1 := add_sub_cancel a b ▸ c.add k
  rw [e c, e l, reach_of_iso f (iso a c) (iso b l)]; exact h.mem c k m

theorem hasSectionRanks_sheaf (Y : X.Over) (pos : 0 < r) (H) : HasSectionRanks (Free.sheaf Y pos H) r := ⟨Free.dim_module, fun {a b s} _ k m => by
  have free : Kernels (Free.module Y pos H) a (b - a) 0 := fun s m u => by
    rw [add_zero, Model.reach, ← Submodule.map_top, Rk.map_bot, LinearMap.ker_eq_bot.2 (Free.injective (by rwa [add_sub_cancel_left]) (u.map _))]; exact le_rfl
  replace free := free.le (Free.isPlain.isOver _) k m
  rw [add_sub_cancel, add_zero, mul_comm] at free
  refine ⟨free, ?_⟩
  obtain ⟨t, e⟩ := OpField.regular (Y.flat.fn s)
  obtain ⟨c, small, unit⟩ := exists_isUnit_add (K := Y.flat.C) (1 - Y.flat.fn s * t)
  obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c
  rw [rank_one_sub (by rw [← mul_assoc, e]), sub_sub_cancel] at small
  refine le_trans (le_of_le_of_eq ?_ ((Free.isPlain.isOver b).reach_const c)) (mul_le_mul_of_nonneg_right (small.trans (Laurent.rank_mul_le_left ..)) dim_nonneg)
  have := (Free.isPlain (Y := Y) (pos := pos) (H := H)).space b
  change mass (mul (Free.module Y pos H) a b s).hom.range ≤ mass (mul (Free.module Y pos H) b b (Y.flat.const c)).hom.range
  rw [← mass_map (mul (Free.module Y pos H) b b (Y.flat.const c)).hom, show _ ⊓ _ = ⊥ from bot_unique ?_]
  · simpa [mass] using mass_mono (LinearMap.map_le_range (f := (mul (Free.module Y pos H) b b (Y.flat.const c)).hom) (p := (mul (Free.module Y pos H) a b s).hom.range))
  rintro _ ⟨⟨x, rfl⟩, z⟩
  replace z := (Free.mul_module (const_mem_sub ..) _).symm.trans (congrArg Subtype.val z)
  rw [fn_const] at z
  exact Subtype.ext (unit.smul_eq_zero.1 (by rw [add_smul, z, Free.mul_module m, ← mul_smul, one_sub_mul, e, sub_self, zero_smul]; exact add_zero 0))⟩

theorem len_seq {M : Y.Mod H} (L : Flat fun _ => M) {s} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (c : IsConvex (b - a).1) :
    Tendsto (fun q => reach M a b (s q)) tripleUltrafilter (𝓝 (len (act L a b (Y.seq s)))) := by
  have w := Free.seq_mem m c
  convert L.tendsto_reach m
  rw [len, ← Rk.map_eq (f := (Mx.img _).subtype) Subtype.val_injective, Submodule.map_bot]
  refine congrArg mass (le_antisymm (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (Free.act_val L w x).symm⟩) ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨⟨_, x, rfl⟩, rfl⟩, (Free.act_val L w _).trans <| (Matrix.mulVec_mulVec ..).trans <|
    congrArg (Matrix.mulVec · x) ((L.limit.mul (Y.wide.one_mem_sub _) w).trans (congrArg _ (_root_.mul_one _)))⟩

namespace NearSectionPair
variable [NeZero d] [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {E : Y.Sheaf H} (L : Flat fun _ => E.M)

theorem HasPencils.vol_eq (h : T.HasPencils) (two : d = 2) (free : HasSectionRanks E 1) (p : 0 ≤ v) : X.vol (T.deg v) = area v * X.vol (T.deg 1) := by
  have smul {v} (p : 0 ≤ v) {t : ℝ} (z : 0 ≤ t) : X.vol (T.deg (t • v)) = t ^ 2 * X.vol (T.deg v) := by rw [map_smul, Submodule.coe_smul, X.vol_smul (T.isConvex p) z]; simp only [two]
  have mid {u v} (k : T.HasPencil u) (q : 0 ≤ u) (p : 0 ≤ v) {t : ℝ} (z : 0 < t) : X.vol (T.deg v) + X.vol (T.deg (v + t • u + t • u)) = 2 * X.vol (T.deg (v + t • u)) := by
    replace p : ∃ w, 0 ≤ w ∧ t • w = v := ⟨_, smul_nonneg (inv_pos.2 z).le p, smul_inv_smul₀ z.ne' v⟩
    obtain ⟨v, p, rfl⟩ := p
    obtain ⟨_, _, _, div, -⟩ := k
    have := E.plain.space
    have e := div.pencil E.regular (T.isConvex p) (T.isConvex q)
    have size {v} (p : 0 ≤ v) : dim E.M (T.deg v) = _ := free.size (T.isConvex p)
    simp only [← map_add, ← smul_add] at e ⊢
    rw [size p, size (add_nonneg p q), size (by positivity)] at e
    rw [smul p z.le, smul (add_nonneg p q) z.le, smul (by positivity) z.le]; linear_combination t ^ 2 * e
  have zero {u} (k : T.HasPencil u) (q : 0 ≤ u) {t : ℝ} (z : 0 ≤ t) : X.vol (T.deg (t • u)) = 0 := by
    have e := mid k q (zero_smul ℝ u).ge one_pos
    simp only [← add_smul] at e; rw [smul q le_rfl, smul q (by norm_num), smul q (by norm_num)] at e
    rw [smul q z]; linear_combination t ^ 2 / 2 * e
  obtain ⟨a, b⟩ := h one_pos
  rw [Rat.cast_one] at a b
  have line {u w} (a : T.HasPencil u) (b : T.HasPencil w) (p : 0 ≤ u) (q : 0 ≤ w) {s t : ℝ} (i : 0 ≤ s) (j : 0 ≤ t) :=
    eq_mul_of_mid (g := fun s => X.vol (T.deg (t • w + s • u))) (by rw [zero_smul, add_zero, zero b q j]) (fun _ _ => Free.vol_nonneg X (T.isConvex (by positivity)))
      (fun x _ s z => by simpa only [add_smul, add_assoc] using mid (v := t • w + x • u) a p (by positivity) z) i
  have x := line a b ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ p.1 p.2
  have y := line b a ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ p.2 zero_le_one
  simp only [Prod.smul_mk, smul_eq_mul, _root_.mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add] at x y
  rw [x, y, area, max_eq_left (show (0 : ℝ) ≤ _ from p.1), max_eq_left (show (0 : ℝ) ≤ _ from p.2), mul_assoc]; rfl

omit [NeZero d] in
theorem clear_near (big : 0 < X.vol (T.deg 1)) (p : 0 ≤ v) {y} (m : mk₃ y ∈ Y.wideSec (T.deg v)) : T.Clear v fun q (_ : Unit) => y q := fun ε z => by
  obtain ⟨a, e, t⟩ := (mem_wideSec (T.isConvex p)).1 m
  refine ((nearby_congr t (mk₃_eq_iff.1 e)).eventually (nearby_cleared (T.isConvex p) (T.isConvex (v := (ε, ε)) ⟨z.le, z.le⟩) ?_ z)).mono fun _ k => by rwa [Set.range_const, map_add]
  rw [show (ε, ε) = ε • (1 : ℝ × ℝ) by ext <;> simp, map_smul, Submodule.coe_smul, X.vol_smul (T.isConvex zero_le_one) z.le]; positivity

theorem HasPencils.isLine (h : T.HasPencils) (big : X.IsBig H) (base : 0 < X.vol (T.deg 1)) (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (fair : HasSectionRanks E r)
    (size : ∀ {v}, 0 ≤ v → r * X.vol (T.deg v) = area v) :
    T.IsLine L ∧ T.IsEven L := by
  replace size {v} (p : 0 ≤ v) : dim E.M (T.deg v) = area v := (fair.size (T.isConvex p)).trans (size p)
  have conv {v w} (l : v ≤ w) : IsConvex (T.deg w - T.deg v).1 := by rw [← map_sub]; exact T.isConvex (sub_nonneg.2 l)
  have seq {v w s} (p : 0 ≤ v) (l : v ≤ w) (m : ∀ q, s q ∈ Y.all.sec ↑(T.deg w - T.deg v)) :
      len (act L (T.deg v) (T.deg w) (Y.seq s)) ∈ Set.Icc (‖Y.seq s‖ * area v) (‖Y.seq s‖ * area w) :=
    ⟨le_of_tendsto_of_tendsto' ((tendsto_mk₃ (Y.fn <| s ·)).mul_const _) (len_seq L m (conv l)) fun q => size p ▸ (fair.mem (T.isConvex p) (conv l) (m q)).1,
      le_of_tendsto_of_tendsto' (len_seq L m (conv l)) ((tendsto_mk₃ (Y.fn <| s ·)).mul_const _) fun q => size (p.trans l) ▸ (fair.mem (T.isConvex p) (conv l) (m q)).2⟩
  have inj {v w} (p : 0 ≤ v) (l : v ≤ w) : Function.Injective (act L (T.deg v) (T.deg w) 1) := by
    have k := (seq (s := 1) p l fun _ => Y.all.one (sub_nonneg.2 (T.mono l))).1
    have e := (mass_map (act L (T.deg v) (T.deg w) 1) ⊤).trans ((tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds).trans (size p))
    rw [Y.seq.map_one, norm_one, one_mul, len, ← mass] at k; rw [Submodule.map_top, top_inf_eq] at e
    exact LinearMap.ker_eq_bot.1 <| bot_unique <| QuaternionForms.saturated_bot <| ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm (show mass _ ≤ 0 by linarith) ENNReal.toReal_nonneg)).resolve_right (Rk_finite _ _)
  refine ⟨⟨size, fun p q => h.generates tidy big L p q (conv le_rfl), inj⟩, fun u v y p q m => ?_⟩
  obtain ⟨y, rfl⟩ := mk₃_surjective y
  have k (δ : ℝ) (z : 0 < δ) : len (act L (T.deg v) (T.deg (v + u)) (mk₃ y)) ∈ Set.Icc (‖mk₃ y‖ * area v) (‖mk₃ y‖ * area (v + u + (δ, δ))) := by
    obtain ⟨C⟩ := (clear_near base q m).nonempty (fun _ _ => Nominal.lies _) T.free z
    have eq : Y.seq C.σ * mk₃ y = Y.seq (C.β · ()) := by
      rw [seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
      exact null_mono C.null fun q => rkOf_le_of_dvd (A := Y.Fn) (C.dvd q ())
    have l : v + u ≤ v + u + (δ, δ) := le_add_of_nonneg_right (Prod.mk_le_mk.2 ⟨z.le, z.le⟩)
    obtain ⟨_, same, narrow, -⟩ := C.narrow.exists (T.deg (v + u))
    rw [← same] at narrow
    replace m : mk₃ y ∈ Y.wideSec ↑(T.deg (v + u) - T.deg v) := by simpa using m
    specialize seq (s := (C.β · ())) p ((le_add_of_nonneg_right q).trans l) fun q => by rw [← map_sub, add_assoc, add_sub_cancel_left]; exact C.num q ()
    rwa [← eq, show act L _ _ (Y.seq C.σ * mk₃ y) = (act L _ (T.deg (v + u + (δ, δ))) 1 ∘ₗ act L _ _ (Y.seq C.σ)) ∘ₗ act L (T.deg v) (T.deg (v + u)) (mk₃ y) from
      LinearMap.ext fun x => ((congrArg _ (act_act L m narrow x)).trans ((act_act L (Y.wide.mul_mem_sub m narrow) (one_mem (T.mono l)) x).trans (congrArg (act L _ _ · x) (one_mul _)))).symm,
      len, LinearMap.range_comp, Rk.map_bot, LinearMap.ker_eq_bot.2 (by exact (inj (add_nonneg p q) l).comp (C.narrow.bijective L _).1),
      show ‖Y.seq C.σ * mk₃ y‖ = ‖mk₃ y‖ from (Laurent.rank_mul_le_right ..).antisymm
        ((congrArg norm (C.narrow.2.unit.inv_mul_cancel_left (mk₃ y))).ge.trans (Laurent.rank_mul_le_right ..))] at seq
  exact ⟨(k 1 one_pos).1, ge_of_tendsto ((tendsto_area _ 1).const_mul _) (eventually_mem_nhdsWithin.mono fun δ z => by simpa using (k δ z).2)⟩

theorem HasPencils.exists_standard [Serves Y.C F] (h : T.HasPencils) (two : d = 2) (big : X.IsBig H) (base : 0 < X.vol (T.deg 1)) (𝒪 : Order Y.C F)
    (free : ∀ r > 0, ∃ E : Y.Sheaf H, HasSectionRanks E r ∧ E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) : ∃ W : Standard S T.ι T.reserved,
      ∀ (D : ℕ) y, Tendsto y tripleUltrafilter (Y.nearby (T.deg (D, D))) → Lies T.reservedᶜ y → ∃ z, W.Jets D (mk₃ y) z := by
  obtain ⟨⟨_, one⟩, E, fair, tidy⟩ := And.intro (free 1 one_pos) (free _ (inv_pos.2 base))
  obtain ⟨L⟩ : Nonempty (Flat fun _ => E.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := h.isLine L big base tidy fair fun p => by rw [h.vol_eq two one.1 p]; field_simp
  obtain ⟨R⟩ := line.nonempty_trivial 𝒪
  refine ⟨R.standard even, fun D y t o => ?_⟩
  have p : (0 : ℝ × ℝ) ≤ (↑D, ↑D) := ⟨D.cast_nonneg, D.cast_nonneg⟩
  have m := (mem_wideSec (T.isConvex p)).2 ⟨y, rfl, t⟩
  exact (R.jets_near p m (clear_near base p m) o).imp fun _ j => j.standard even m (lies_mk₃ o.apply)

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
