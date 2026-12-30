import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.EvenSystems
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.FrameIndependence
import Gln.GaussianModel.RankTwo.TameSystems.Basic

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

namespace Change
variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] [Complete Ω] [Complete Ω'] [Complete Ω'']
  {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} {V'' : Variety Ω'' (Fin 2)} {ι : Type} [Finite ι]

theorem _root_.Maass.Variety.hullAt_family (V : Variety Ω (Fin 2)) (X a Λ) : V.family.hullAt (fun _ => X) a Λ = V.hull X a Λ :=
  (V.family.lim_const (V.hull X (fun i => a i * 1) (Λ * 1 ^ Fintype.card (Fin 2)) / 1 ^ Fintype.card (Fin 2))).trans (by simp)

theorem _root_.Maass.Variety.modest {X : Sys Ω} (x : X.Over V.const V.field) : V.family.Modest fun _ => X :=
  ⟨.of_forall fun _ => x, ⟨X.size / X.rank, .of_forall fun _ => (div_mul_cancel₀ _ x.pos.ne').ge⟩, fun i ε e => by
    simpa only [tilt_family] using ((eventually_gt_atTop 0).and ((V.height i).eventually_tilt_lt X e)).exists⟩

theorem mem_of_generate (e : Change V V') (σ : PartialFieldEmb V'.field Ω'') {F : SubField Ω''} (c : ∀ (ι : Type) [Finite ι] (X : Ω'.Sub ι), V'.const X → F (σ X))
    (f : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), V.field X → F (σ (e X))) {X : Ω'.Sub ι} (x : V'.field X) : F (σ X) :=
  (e.generate (F := σ.preimage F)
    (fun _ _ _ h => ⟨V'.le h, c _ _ h⟩) (fun _ _ _ h => ⟨e.field h, f _ _ h⟩) x).2

theorem isBox_sys (e : Change V V') {W a} {u ε : ℝ} (h : Height.IsBox V.height W a (ε ^ 2 * u) (ε ^ 2)) (d : ∀ i, a i ∈ Set.Ico 0 u) (e0 : 0 < ε) (e1 : ε ≤ 1) :
    ∃ W', Height.IsBox V'.height W' a (66 * ε * u) (10 * ε) ∧ ∏ i, W' i = e.sys (∏ i, W i) :=
  ⟨_, ⟨fun i => e.over_sys (h.over i), fun i => e.even_sys (h.over i) (h.same i) (d i).1 (d i).2 e0 e1,
    fun n => e.even_sys (h.over _) (h.other n) le_rfl ((d 0).1.trans_lt (d 0).2) e0 e1⟩, (Sys.map_prod _ V.le fun i _ => h.over i).symm⟩

theorem exists_comp (e' : Change V' V'') (e : Change V V') : ∃ c : Change V V'', ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), V.field X → c X = e' (e X) :=
  ⟨.ofSkew (e'.toPartialFieldEmb.comp e.toPartialFieldEmb fun _ _ _ => e.field) (fun x => e'.const (e.const x)) (fun x => e'.field (e.field x))
    (fun c f => e'.generate c fun _ _ _ => e.mem_of_generate _ (fun _ _ _ x => c (e'.const x)) f)
    (fun n a l => (e'.rawHull (e.const n) (e.field a) l).trans (e.rawHull n a l)) fun i x p q => (e'.skew i (e.field x) p q).trans (e.skew i x p q), fun _ _ _ _ => rfl⟩

@[irreducible] def comp (e' : Change V' V'') (e : Change V V') : Change V V'' := (exists_comp e' e).choose

theorem comp_apply (e' : Change V' V'') (e : Change V V') {X : Ω.Sub ι} (x : V.field X) : e'.comp e X = e' (e X) := by
  unfold comp; exact (exists_comp e' e).choose_spec ι X x

end Change

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Tensor (Ω' n)]

structure Changes (𝓕 : Varieties Ω (Fin 2)) (𝓖 : Varieties Ω' (Fin 2)) where
  term (n) : Change (𝓕.term n) (𝓖.term n)
  filter_eq : 𝓖.𝒰 = 𝓕.𝒰 := by rfl
  unit_eq : 𝓖.unit = 𝓕.unit := by rfl

def Change.family {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} (e : Change V V') : Changes V.family V'.family := { term _ := e }

namespace Changes
variable {𝓕 : Varieties Ω (Fin 2)} {𝓖 : Varieties Ω' (Fin 2)} (e : Changes 𝓕 𝓖) {X Y : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {κ : I → ℝ} {Λ : ℝ}

def sys (X : ∀ n, Sys (Ω n)) (n) : Sys (Ω' n) := (e.term n).sys (X n)

def scale (k : I → ℕ) : Changes (𝓕.scale k) (𝓖.scale k) := ⟨e.term, e.filter_eq, by ext; simp [e.unit_eq]⟩

@[simp] theorem scale_sys (k) : (e.scale k).sys = e.sys := rfl

theorem eventually (e : Changes 𝓕 𝓖) {p : I → Prop} (h : ∀ᶠ n in 𝓕.𝒰, p n) : ∀ᶠ n in 𝓖.𝒰, p n := e.filter_eq ▸ h

theorem lim (e : Changes 𝓕 𝓖) {f g : I → ℝ} (h : ∀ᶠ n in 𝓕.𝒰, g n = f n) : 𝓖.lim g = 𝓕.lim f := by rw [← 𝓕.lim_congr h, Varieties.lim, e.filter_eq]; rfl

theorem «over» (x : 𝓕.Over X) : 𝓖.Over (e.sys X) := e.eventually (x.mono fun n => (e.term n).over_sys)

theorem sys_pows (x : 𝓕.Over X) (k : I → ℕ) : ∀ᶠ n in 𝓖.𝒰, e.sys (fun n => X n ^ k n) n = e.sys X n ^ k n :=
  e.eventually (x.mono fun n x => Sys.map_pow _ (𝓕.term n).le x _)

theorem tilt (x : 𝓕.Over X) (i) (l : 0 ≤ Λ) : 𝓖.tilt (e.sys X) i Λ = 𝓕.tilt X i Λ :=
  e.lim (x.mono fun n x => by rw [e.unit_eq, sys, (e.term n).tilt_sys i x (𝓕.mul_unit_nonneg_for_price l n)])

private theorem exists_error (a : Fin 2 → ℝ) {ε : ℝ} (p : 0 < ε) : ∃ C ≥ 1, (∀ i, a i < C) ∧ ∃ δ > 0, δ ≤ 1 ∧ 66 * δ * C ≤ ε ∧ 10 * δ ≤ ε := by
  obtain ⟨C, l, h⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_gt_atTop (a i))).exists
  obtain ⟨δ, d, k⟩ := Degree.exists_small (fun δ => max (δ - 1) (66 * δ * C - ε)) (b := 0) (by simpa)
  rw [max_lt_iff] at k
  exact ⟨C, l, h, δ, d, by linarith [k.1], by linarith [k.2], by nlinarith [k.2]⟩

theorem sys_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : ∀ᶠ n in 𝓖.𝒰, e.sys (X * Y) n = (e.sys X * e.sys Y) n :=
  e.eventually ((x.and y).mono fun n h => Sys.map_mul _ (𝓕.term n).le h.1 h.2)

theorem hullIn (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : 𝓖.hullIn (e.sys X) κ Λ = 𝓕.hullIn X κ Λ :=
  e.lim (x.mono fun n x => congrArg (· / _) ((e.term n).hull_sys x (mul_nonneg l (p n).le)))

variable [∀ n, Complete (Ω n)] [∀ n, Complete (Ω' n)]

theorem rational_iff (x : 𝓕.Over X) : 𝓖.Rational (e.sys X) ↔ 𝓕.Rational X :=
  ⟨fun h => ⟨x, by simpa [e.tilt x] using h.bdd⟩, fun h => ⟨e.over x, by simpa [e.tilt x] using h.bdd⟩⟩

theorem rational (x : 𝓕.Rational X) : 𝓖.Rational (e.sys X) := (e.rational_iff x.over).2 x

theorem deg (x : 𝓕.Over X) : 𝓖.deg (e.sys X) = 𝓕.deg X := funext fun i => by simp [Varieties.deg, e.tilt x]

theorem even (x : 𝓕.Even X a) : 𝓖.Even (e.sys X) a := by
  refine ⟨e.over x.over, fun i ε p => e.eventually ?_⟩
  obtain ⟨C, l, b, δ, d0, d1, s, t⟩ := exists_error a p
  filter_upwards [x.over, x.even i _ (pow_pos d0 2)] with n o h
  have u := 𝓕.unit_pos n
  rw [e.unit_eq]
  exact ((e.term n).even_sys (u := C * 𝓕.unit n) o (h.mono (by gcongr; nlinarith) le_rfl) (mul_nonneg (x.nonneg i) u.le) (by gcongr; exact b i) d0 d1).mono
    (by nlinarith) t

theorem box (x : 𝓕.Box X a) : 𝓖.Box (e.sys X) a := fun ε p => e.eventually <| by
  obtain ⟨C, l, b, δ, d0, d1, s, t⟩ := exists_error a p
  filter_upwards [x _ (pow_pos d0 2)] with n ⟨V, h, v⟩
  have u := 𝓕.unit_pos n
  rw [e.unit_eq, sys, ← v]
  exact ((e.term n).isBox_sys (u := C * 𝓕.unit n) (h.mono (by gcongr; nlinarith) le_rfl) (fun i => ⟨mul_nonneg (x.even.nonneg i) u.le, by gcongr; exact b i⟩) d0 d1).imp
    fun _ h => ⟨h.1.mono (by nlinarith) t, h.2⟩

theorem fineBox {k} (p : ∀ n, 0 < k n) (x : 𝓕.FineBox k X) : 𝓖.FineBox k (e.sys X) := fun j ε z => e.eventually <| by
  obtain ⟨C, l, b, δ, d0, d1, s, t⟩ := exists_error 1 z
  filter_upwards [x ((j + 1) * 2) _ (pow_pos d0 2)] with n ⟨V, h, v⟩
  have u := 𝓕.unit_pos n
  have k1 : (1 : ℝ) ≤ k n := Nat.one_le_cast.2 (p n)
  have k0 := one_pos.trans_le k1
  rw [pow_mul, ← div_pow] at h
  rw [e.unit_eq, sys, ← v]
  refine ((e.term n).isBox_sys (u := C * (k n * 𝓕.unit n)) (h.mono (by gcongr; rw [← mul_assoc]; exact le_mul_of_one_le_left u.le (one_le_mul_of_one_le_of_one_le l k1)) le_rfl) (fun i => ⟨by positivity, lt_mul_left (by positivity) (b i)⟩)
    (by positivity) ((div_le_self d0.le (one_le_pow₀ k1)).trans d1)).imp fun _ h => ⟨h.1.mono ?_ ?_, h.2⟩
  · grw [← s]; exact le_of_eq (by field_simp; ring)
  · rw [← mul_div_assoc]; gcongr; all_goals simp [k1]

theorem absorbs_baseChange (x : 𝓕.Over X) (p : ∀ n, 0 < κ n) (h : 𝓕.Swallows X κ) : 𝓖.Swallows (e.sys X) κ := by
  obtain ⟨k, B, z, b, h⟩ := h
  have o : 𝓕.Over B := (b.box z).even.over
  refine ⟨k, _, z, e.fineBox z b, fun Λ l => ?_⟩
  rw [← Varieties.hullIn_congr (e.sys_mul x o) (.of_forall fun _ => rfl), e.hullIn (x.mul o) (fun n => by have := p n; have := z n; positivity) l]
  exact h Λ l

theorem isPad (x : 𝓕.IsPad X κ a) (h : 𝓕.Swallows X κ) : 𝓖.IsPad (e.sys X) κ a := by
  have o := x.box.even.over
  have f := (e.hullIn o x.unit_pos (Finset.prod_nonneg fun i _ => (x.pos i).le)).trans x.full
  exact ⟨x.pos, x.unit_pos, e.box x.box, f, 
    mul_one (e.sys X) ▸ Varieties.Swallows.absorbed (by rw [mul_one]; exact e.absorbs_baseChange o x.unit_pos h) (e.box x.box) x.pos x.unit_pos f .one⟩

theorem eventually_isPad₂ (s) : ∀ᶠ T : 𝓕.Pad in 𝓕.late s, 𝓖.IsPad (e.sys T.sys) T.κ T.width :=
  (Varieties.eventually_swallows_sys_mul s .one).mono fun T h => e.isPad T.isPad (by simpa using h)

theorem fits {B} (x : 𝓕.Over X) (y : 𝓕.Over Y) (b : 𝓕.Over B) (p : ∀ n, 0 < κ n) (h : 𝓕.Fits B (X * Y) κ) : 𝓖.Fits (e.sys B) (e.sys X * e.sys Y) κ :=
  fun ε z => (h ε z).mono fun m h => by
    rw [← e.hullIn ((x.mul y).mul (b.pow m)) p (by positivity)] at h
    refine h.trans_eq' (Varieties.hullIn_congr ?_ (by simp))
    filter_upwards [e.sys_mul (x.mul y) (b.pow m), e.sys_mul x y, e.sys_pows b fun _ => m] with n f g h using f.trans (congrArg₂ (· * ·) g h)

theorem _root_.RankTwoForms.Change.hull_eq {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} {X : Sys Ω}
    (e : Change V V') (x : X.Over V.const V.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : V'.hull (e.sys X) a Λ = V.hull X a Λ := by
  have m := Variety.modest x
  obtain ⟨B, b⟩ := V.family.exists_box (a := 1) (by simp)
  obtain ⟨T, κ, t, s, f⟩ := Varieties.exists_fits (fun _ : Unit => m) b p
  have o := t.box.even.over
  rw [← V.hullAt_family, ← V'.hullAt_family, ← t.hullIn_eq_hullAt b (f ()) m l, ← e.family.hullIn (o.mul m.over) t.unit_pos l,
    Varieties.hullIn_congr (e.family.sys_mul o m.over) (.of_forall fun _ => rfl)]
  exact ((e.family.isPad t s).hullIn_eq_hullAt (e.family.box b) (e.family.fits o m.over b.even.over t.unit_pos (f ())) (Variety.modest (e.over_sys x)) l).symm

theorem hullAt (x : 𝓕.Over X) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : 𝓖.hullAt (e.sys X) a Λ = 𝓕.hullAt X a Λ :=
  e.lim <| x.mono fun n x => by have u := 𝓕.unit_pos n; rw [e.unit_eq, sys, (e.term n).hull_eq x (fun i => mul_pos (p i) u) (by positivity)]

theorem hull (x : 𝓕.Over X) (l : 0 ≤ Λ) : 𝓖.hull (e.sys X) Λ = 𝓕.hull X Λ := iInf_congr fun a => e.hullAt x a.2 l

theorem vol_cls (x : 𝓕.Rational X) : 𝓖.vol (𝓖.cls (e.sys X)) = 𝓕.vol (𝓕.cls X) := Cycles.volume_unique (𝓖.isInter.volume (e.rational x)) fun Λ l ε z => by
  filter_upwards [𝓕.isInter.volume x Λ l ε z, self_mem_nhdsWithin] with η h (p : 0 < η)
  filter_upwards [h, eventually_gt_atTop 0] with m h q
  rw [← e.hullAt (x.over.pow m) (fun _ => by positivity) (by positivity)] at h
  rwa [show 𝓖.hullAt (e.sys X ^ m) _ _ = 𝓖.hullAt (e.sys (X ^ m)) _ _ from 𝓖.lim_congr ((e.sys_pows x.over fun _ => m).mono fun n h => by rw [Pi.pow_apply, ← h]; rfl)]

theorem cls_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓖.cls (e.sys (X * Y)) = 𝓖.cls (e.sys X) + 𝓖.cls (e.sys Y) :=
  (Varieties.cls_congr (e.sys_mul x.over y.over)).trans (Varieties.cls_mul (e.rational x) (e.rational y))

theorem inter_cls (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓖.inter (𝓖.cls (e.sys X) * 𝓖.cls (e.sys Y)) = 𝓕.inter (𝓕.cls X * 𝓕.cls Y) := by
  have h := e.vol_cls (x.mul y)
  have p := e.vol_cls x
  have q := e.vol_cls y
  simp only [e.cls_mul x y, Varieties.cls_mul x y, Varieties.vol_eq_dot, ← Varieties.dot_apply, map_add, LinearMap.add_apply] at h p q ⊢
  linarith [Varieties.dot_comm (𝓕.cls X) (𝓕.cls Y), Varieties.dot_comm (𝓖.cls (e.sys X)) (𝓖.cls (e.sys Y))]

end Changes
end RankTwoForms
