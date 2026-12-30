import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.RowMaps

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Free (act)

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β γ : Type} [OpField K] [OpField F] [Fintype α] [Fintype β] {k l n : ℕ} {v : ℝ × ℝ} {r : ℝ} {g : 𝔖} {Z : Set Site}

abbrev copy {α β : Type} (g : 𝔖) (x : Matrix α β K) : Matrix α β K := x.map (MulSemiringAction.toRingHom 𝔖 K g)

variable (K) in
theorem exists_swap [Consts K F] [Serves K F] {J : Site ↪ Site} (d : Disjoint (.range J) Z) (fix : ∀ t ∈ Z, g t = t) {A : Set F} (c : A.Countable) :
    ∃ θ : K, IsUnit θ ∧ Lies Zᶜ θ ∧ ∀ x ∈ A, emb K F θ * x = g • x * emb K F θ := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 c
  obtain ⟨T, c, o⟩ := exists_lies (x, g • x)
  obtain ⟨θ, u, l, e⟩ := Serves.out (K := K) g (T ∩ Z) x (c.mono Set.inter_subset_left) (fix · ·.2)
  obtain ⟨k, same, l⟩ := Free.exists_into c l J
  refine ⟨k • θ, u.map (MulSemiringAction.toRingHom 𝔖 K k), l.mono (Set.union_subset (fun _ m n => m.2 ⟨m.1, n⟩) d.subset_compl_right), fun _ m => ?_⟩
  obtain ⟨n, rfl⟩ := sub m
  replace e := congrArg (k • ·) (show emb K F θ * _ = _ * emb K F θ from e n)
  simp only [smul_mul'] at e
  rwa [show k • x n = _ from congrArg (·.1 n) (o.fixed same), show k • g • x n = _ from congrArg (·.2 n) (o.fixed same), ← show emb K F (k • θ) = k • emb K F θ from OpHom.map_smul' ..] at e

section
variable [Consts K F] {S : Twin K F} (fix : ∀ t ∈ S.A, g t = t) {z : Up F}
include fix

theorem Pads.IsSample.copy : S.IsSample v z → S.IsSample v (g • z) := by
  rintro ⟨c, rfl⟩
  refine ⟨g • c, .trans (congrArg _ (funext fun q => ?_)) (smul_mk₃ ..).symm⟩
  simp only [comb_eq, Pads.pad, Finset.smul_sum, smul_mul', ← map_smul (emb K F) g, (S.lies_E ..).fixed fix, (S.lies_V ..).fixed fix]; rfl

theorem Twin.IsConst.copy : S.IsConst z → S.IsConst (g • z) := by
  rintro ⟨c, o, rfl⟩
  exact ⟨(g • c ·), fun q => ((o q).image g).mono (Set.image_subset_iff.2 fun t n m => n (g.injective (fix _ m) ▸ m)), smul_mk₃ g c ▸ OpHom.map_smul' ..⟩

theorem Pads.Frac.copy {y : Matrix γ β (Up F)} {z : Matrix γ α (Up F)} : S.Frac v r y z → S.Frac v r (copy g y) (copy g z) := by
  rintro ⟨q, p, a, b, e, l⟩
  exact ⟨Yoneda.copy g q, Yoneda.copy g p, (a · · |>.copy fix), (b · · |>.copy fix), by simp only [← Matrix.map_mul, e], l.trans (Mx.rk_map (Laurent.rank_smul g) q).ge⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a b c : Deg H} {M : Y.Mod H}

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) {L : Flat fun _ => M} {s t : I → Y.Ring} {𝒪 : Order Y.C F}

structure IsFree (a b : Deg H) (s : I → Y.Ring) : Prop where
  mem (q : I) : s q ∈ Y.all.sec ↑(b - a)
  lies : Lies T.reservedᶜ s

variable {T}

theorem IsFree.mul (k : T.IsFree b c t) (h : T.IsFree a b s) : T.IsFree a c (t * s) :=
  ⟨fun q => Y.all.mul_mem_sub (h.mem q) (k.mem q), (lies_prod.2 ⟨h.lies, k.lies⟩).of (by simp +contextual)⟩

theorem IsFree.add (h : T.IsFree a b s) (k : T.IsFree a b t) : T.IsFree a b (s + t) :=
  ⟨fun q => add_mem (h.mem q) (k.mem q), (lies_prod.2 ⟨h.lies, k.lies⟩).of (by simp +contextual)⟩

theorem IsFree.one : T.IsFree a a 1 := ⟨fun _ => Y.all.one_mem_sub a, .of_fixed smul_one⟩

theorem IsFree.smul (h : T.IsFree a b s) (fix : ∀ t ∈ T.reserved, g t = t) : T.IsFree a b (g • s) :=
  ⟨(Y.hasSwaps.copy g <| h.mem ·), (h.lies.image g).mono (Set.image_subset_iff.2 fun _ n m => n (g.injective (fix _ m) ▸ m))⟩

variable (M) in
abbrev IsFree.maps (h : T.IsFree a b s) : T.Maps M a b := .ofSeq a b M T h.mem h.lies

theorem exists_const {c : Y.flat.C} (o : Lies T.reservedᶜ c) : ∃ s, (∀ a, T.IsFree a a s) ∧ Y.seq s = emb _ _ c := by
  obtain ⟨x, rfl⟩ := mk₃_surjective c
  choose y e using fun q => UltraPower.mk_surjective late (x q)
  obtain ⟨U, le, count, o⟩ := o.exists_countable
  obtain ⟨g, fix, l⟩ := Free.exists_into count (Nominal.lies (Y.const <| y ·)) T.free
  refine ⟨_, fun a => ⟨fun _ => Y.hasSwaps.copy g (const_mem_sub ..), l.mono (Set.union_subset (Set.inter_subset_left.trans le) T.off_free.subset_compl_right)⟩, ?_⟩
  rw [← o.fixed fix, smul_mk₃, seq_apply]
  exact .trans (congrArg _ (funext fun q => (fn_smul g _).trans (by rw [fn_const, e]; exact (OpHom.map_smul' ..).symm))) (emb_mk₃ _).symm

theorem IsFree.lim (h : T.IsFree a a s) (v x) : (h.maps M).lim L v x = act L _ _ (Y.seq s) x :=
  Maps.lim_ofSeq L _ _ (Free.seq_mem h.mem (by rw [sub_self]; exact Divisors.unit_mem (zero_mem _))) x

variable (T L 𝒪) in
structure Sited (a : Deg H) (k : ℕ) extends T.Frame L 𝒪 a k where
  lies_G {e} : e ∈ base → Lies T.reserved (G e)
  lies_P (i j) : Lies T.reserved (P i j)

theorem nonempty_sited [Serves Y.C F] (A : T.Frame L 𝒪 a k) : Nonempty (T.Sited L 𝒪 a k) := by
  have := A.countable.to_subtype
  obtain ⟨U, count, on, sub⟩ : ∃ U : Set Site, U.Countable ∧ Lies U (fun e : A.base => A.G e, fun i j => A.P i j) ∧ S.A ⊆ U :=
    (exists_lies _).elim fun _ h => ⟨_, h.1.union S.countable, h.2.mono Set.subset_union_left, Set.subset_union_right⟩
  have change {g : 𝔖} (fix : ∀ t ∈ U ∩ T.reserved, g t = t) : ∃ B : Matrix _ _ (Up F), ∀ e ∈ A.base, B *ᵥ A.G e = g • A.G e := by
    obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range fun p : A.base × Fin k => A.G p.1 p.2)
    obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := Serves.out (K := Up Y.C) g _ x (count.mono Set.inter_subset_left) fix
    obtain ⟨h, same, l⟩ := Free.exists_into count (l.of (y := θ⁻¹.1) fun g e => θ.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', θ.mul_inv, smul_one])) T.free
    replace l := l.mono (T := T.reservedᶜ) (Set.union_subset (fun _ m n => m.2 ⟨m.1, n⟩) T.off_free.subset_compl_right)
    obtain ⟨s, free, val⟩ := exists_const l
    refine ⟨emb _ (Up F) θ.1 • copy h⁻¹ (mat A A ((free a).maps M)), fun y m => funext fun i => ?_⟩
    have k := congrArg (h⁻¹ • ·) ((congrFun (mat_G A A _ y) i).trans (G_const A l (fun v x => val ▸ (free a).lim v x) (A.mem m).1.isOdd i))
    replace same (i) : h⁻¹ • A.G y i = A.G y i := inv_smul_eq_iff.2 (congrArg (·.1 ⟨y, m⟩ i) (on.fixed same)).symm
    simp only [mulVec, dotProduct, Finset.smul_sum, smul_mul', same, ← map_smul (emb (Up Y.C) (Up F)) h⁻¹, inv_smul_smul] at k
    obtain ⟨n, eq⟩ : ∃ n, x n = A.G y i := sub ⟨(⟨y, m⟩, i), rfl⟩
    rw [smul_mulVec]
    refine (congrArg (emb _ (Up F) θ.1 * ·) k).trans ?_
    rw [← mul_assoc, Pi.smul_apply, ← eq, show emb _ (Up F) θ.1 * _ = _ * emb _ (Up F) θ.1 from e n, mul_assoc, ← map_mul, θ.mul_inv, map_one, _root_.mul_one]
  obtain ⟨g, fix, lies⟩ := Free.exists_into (count.mono (Set.inter_subset_left (t := T.reserved))) on T.spare
  replace lies := lies_prod.1 (lies.mono (T := T.reserved) (Set.union_subset (fun _ m => m.1.2) Set.subset_union_right))
  obtain ⟨⟨B, fwd⟩, D, bwd⟩ := And.intro (change fix) (change (g := g⁻¹) fun t m => Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm)
  have val (Z : Matrix (Fin k) (Fin k) (Up F)) (x) : copy g Z *ᵥ (g • x) = g • (Z *ᵥ x) := funext fun i => (RingHom.map_mulVec (MulSemiringAction.toRingHom 𝔖 _ g) Z x i).symm
  have all {Z Z' : Matrix (Fin k) (Fin k) (Up F)} (h : ∀ e ∈ A.base, Z *ᵥ A.G e = Z' *ᵥ A.G e) (e) : Z *ᵥ A.G e = Z' *ᵥ A.G e := by
    rw [← A.fix e, mulVec_mulVec, A.ext h, mulVec_mulVec]
  have one : (copy g A.P).map (emb _ (Up F)) = copy g A.one := Matrix.ext fun _ _ => OpHom.map_smul' ..
  have cols {α : Type} {e : α → _} (m : ∀ j, e j ∈ A.base) : mx (B *ᵥ A.G ·) e = copy g (mx A.G e) := Matrix.ext fun i j => congrFun (fwd _ (m j)) i
  have keep : ∀ t ∈ S.A, g t = t := fun t m => fix t ⟨sub m, .inl (.inl m)⟩
  refine ⟨⟨(B *ᵥ A.G ·), copy g A.P, A.coords.change (D := copy g D) fun e => ?_, by rw [← Matrix.map_mul, A.idem], fun e => ?_, A.base, A.countable,
    fun m => (A.mem m).imp_right fun h i => by rw [fwd _ m]; exact 𝒪.smul g (h i), fun p q => ?_, fun l => ?_⟩, fun {e} m => ?_, fun i j => (lies.2.apply i).apply j⟩
  · rw [mulVec_mulVec, all (Z' := 1) fun e m => by rw [← mulVec_mulVec, fwd e m, val, bwd e m, smul_inv_smul, one_mulVec], one_mulVec]
  · rw [mulVec_mulVec]; exact all (fun e m => by rw [← mulVec_mulVec, fwd e m, one, val, A.fix]) e
  · obtain ⟨r, e, m, l, f⟩ := A.narrow p q
    exact ⟨r, e, m, l, by rw [one, cols m]; exact f.copy keep⟩
  · rw [Mx.rk_map (Laurent.rank_smul g)] at l
    obtain ⟨α, fin, e, w, m, c, l, f, f'⟩ := A.low l
    refine ⟨α, fin, e, copy g w, m, (c · · |>.copy keep), ?_⟩
    rw [one, cols m, ← Matrix.map_mul, Mx.rk_map (Laurent.rank_smul g)]; exact ⟨l, f.copy keep, f'.copy keep⟩
  · exact (congrArg (Lies _) (fwd e m)).mpr (lies.1.apply ⟨e, m⟩)

variable (A : T.Sited L 𝒪 a k) (B : T.Sited L 𝒪 b l) (C : T.Sited L 𝒪 c n)

open scoped Classical in
def sec (s : I → Y.Ring) : Matrix (Fin l) (Fin k) (Up F) := if h : T.IsFree a b s then mat A.1 B.1 (h.maps M) else 0

theorem sec_eq (h : T.IsFree a b s) : sec A B s = mat A.1 B.1 (h.maps M) := by rw [sec, dite_eq_left_of_eq_true (eq_true h)]

theorem sec_add (h : T.IsFree a b s) (k : T.IsFree a b t) : sec A B (s + t) = sec A B s + sec A B t := by
  rw [sec_eq _ _ h, sec_eq _ _ k, sec_eq _ _ (h.add k)]
  refine mat_add _ _ fun v => L.lim_surjective.forall.2 fun x => ?_
  rw [Maps.lim_lim, Maps.lim_lim, Maps.lim_lim, ← map_add]
  exact congrArg _ (funext fun q => congr($(mul_add_hom (M := M) (a := a + T.deg v) (b := b + T.deg v) (by simpa using h.mem q) (by simpa using k.mem q)) (x q)))

theorem sec_mul {u} (h : T.IsFree a b s) (k : T.IsFree b c t) (m : T.IsFree a c u) (e : Y.seq u = Y.seq (t * s)) : sec B C t * sec A B s = sec A C u := by
  rw [sec_eq _ _ h, sec_eq _ _ k, sec_eq _ _ m]
  refine mat_mul _ _ _ fun v x => .trans (b := ((k.mul h).maps M).lim L v x) (Subtype.ext (by rw [Maps.val_ofSeq, Maps.val_ofSeq, e])) ?_
  obtain ⟨x, rfl⟩ := L.lim_surjective x
  rw [Maps.lim_lim, Maps.lim_lim, Maps.lim_lim]
  exact congrArg _ (funext fun q => (Over.mul_mul (b := b + T.deg v) (by simpa using h.mem q) (by simpa using k.mem q) _).symm)

theorem sec_const {c : Y.flat.C} (h : T.IsFree a a s) (e : Y.seq s = emb _ _ c) : sec A A s = emb (Up Y.C) (Up F) c • A.one := by
  have o : Lies T.reservedᶜ c := (emb _ Y.flat.Fn).lies_iff.1 (e ▸ h.lies.of fun g k => by rw [← seq_smul, k])
  rw [sec_eq _ _ h, mat_eq (Z := emb (Up Y.C) (Up F) c • 1) fun y m => funext fun i => ?_, Matrix.smul_mul, Matrix.one_mul]
  rw [smul_mulVec, one_mulVec]
  exact (commute_off (K := Up Y.C) o ((A.lies_G m).apply i)).eq.trans (G_const _ o (fun v x => e ▸ h.lim v x) (A.mem m).1.isOdd i).symm

theorem sec_one : sec A A 1 = A.one := by rw [sec_const A (c := 1) .one (by rw [map_one, map_one]), map_one, one_smul]

theorem sec_congr (h : T.IsFree a b s) (k : T.IsFree a b t) (e : Y.seq s = Y.seq t) : sec A B s = sec A B t :=
  (sec_mul A A B .one k h (by rwa [_root_.mul_one])).symm.trans (sec_mul A A B .one k k (by rw [_root_.mul_one]))

theorem sec_smul (h : T.IsFree a b s) (fix : ∀ t ∈ T.reserved, g t = t) : sec A B (g • s) = copy g (sec A B s) := by
  obtain ⟨θ, u, o, e⟩ := exists_swap Y.flat.C T.off_free fix ((Set.countable_range fun p : _ × _ => (up T.ι (sec A B s p.1 p.2) : Y.flat.Fn)).insert (Y.seq s))
  obtain ⟨t, free, val⟩ := exists_const (T := T) o
  have k := (sec_mul A B B h (free b) ((free b).mul h) rfl).trans (sec_mul A A B (free a) (h.smul fix) ((free b).mul h) (by
    rw [RingHom.map_mul, RingHom.map_mul, val, seq_smul]; exact e _ (.inl rfl))).symm
  rw [sec_const _ (free a) val, sec_const _ (free b) val, Matrix.smul_mul, show emb (Up Y.C) (Up F) θ • A.one = A.one * diagonal fun _ => emb (Up Y.C) (Up F) θ from
    Matrix.ext fun i j => by rw [mul_diagonal]; exact commute_off (K := Up Y.C) o ((emb _ (Up F)).lies_iff.2 (A.lies_P i j)), ← Matrix.mul_assoc, sec_eq _ _ h,
    sec_eq _ _ (h.smul fix), one_mat, mat_one, ← sec_eq, ← sec_eq] at k
  refine Matrix.ext fun i j => (u.map (emb (Up Y.C) (Up F))).mul_left_injective ((mul_diagonal ..).symm.trans ((congrFun₂ k i j).symm.trans ((up T.ι).injective ?_)))
  refine (map_mul ..).trans (.trans ?_ (map_mul ..).symm)
  rw [T.up_emb θ]; exact (e _ (.inr ⟨(i, j), rfl⟩)).trans (congrArg (· * _) ((up T.ι).map_smul' ..).symm)

variable [Serves Y.C F]

theorem Generates.tendsto_dim (g : T.Generates L a) (A : T.Frame L 𝒪 a k) : Tendsto (fun n : ℕ => dim M (a + T.deg (n, n)) / n ^ 2) atTop (𝓝 (Mx.rk A.P)) := by
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => ?_⟩
  · obtain ⟨_, e, -, -, f⟩ := A.narrow one_pos (half_pos (sub_pos.2 l))
    filter_upwards [eventually_gt_atTop 0] with n p
    have k := (ENNReal.ofReal_le_ofReal_iff dim_nonneg).1 ((S.le_Rk_image _ (n, n)).trans <| (A.coords.obeys.Rk_image_le (T.isRow L a) e _).trans <|
      (Rk.mono_left le_top).trans (T.Rk_letters L a _).le)
    rw [area_diag n.cast_nonneg, ← le_div_iff₀ (by positivity)] at k
    linarith [rk_hom (emb _ (Up F)) A.P ▸ f.rk_le]
  obtain ⟨ε, p, lt⟩ := exists_pos_mul_lt (sub_pos.2 l) 2
  obtain ⟨_, e, -, h⟩ := g.exists_letters one_pos p
  have z := Mx.rk_nonneg A.P
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually (A.coords.large e (r := Mx.rk A.P + ε) <|
    lt_add_of_le_of_pos (A.one_mul_matrix e ▸ (Mx.rk_mul_le_left ..).trans (rk_hom ..).le) p)] with n pos k
  specialize h n (mod_cast pos)
  rw [Rat.cast_natCast] at h
  replace k := add_le_add h.le k
  rw [Rk.add_of_le le_top bot_le, Rk_letters, area_diag n.cast_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← add_mul, ← div_le_iff₀ (by positivity)] at k
  linarith

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
