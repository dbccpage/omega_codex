import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology
open Summit.Model (dim)
open Summit.Model.Over (mul loss IsPlain IsRegular)
open Transport (fixed mapRank)

variable {P ι : Type} [Divisors P] {d n₀ r : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e e' g : Point}

namespace Poly

variable (Q : Poly ι X H n₀ r) {t : ℚ≥0} {n : ι}

def monomial (n : ι) (α : Fin (r + 1) → ℚ≥0) : X.F := (X.chart n₀).x (∑ j, (α j : ℚ) • Q.vertex n j)

def forms (t : ℚ≥0) (n : ι) : AddSubgroup X.F := .closure (Q.monomial n '' {α | ∑ j, α j = t})

theorem val_le {α : Fin (r + 1) → ℚ≥0} (h : ∑ j, α j = t) (n p) : X.val n₀ p (∑ j, (α j : ℚ) • Q.vertex n j) ≤ ((t : ℝ) • Q.deg n).1 p := by
  simpa [← h, map_rat_smul, Rat.smul_def, Finset.sum_mul, show ((∑ j, α j : ℚ≥0) : ℝ) = _ from map_sum (NNRat.castHom ℝ) ..] using Finset.sum_le_sum (s := .univ) fun j _ =>
    mul_le_mul_of_nonneg_left ((Q.greatest n p).2 ⟨j, rfl⟩) ((α j).cast_nonneg (α := ℝ))

theorem forms_mem (Y : X.Over) {f} (h : f ∈ Q.forms t n) : fixed Y f ∈ Subring.center Y.Ring ∧ fixed Y f ∈ Y.all.sec ((t : ℝ) • Q.deg n) :=
  (AddSubgroup.closure_le (((Subring.center Y.Ring).toAddSubgroup ⊓ Y.all.sec _).comap (.mk' (fixed Y) fun _ _ => by ext; simp [fixed]))).2
    (Set.forall_mem_image.2 fun _ k => ⟨(unit Y _).2, unit_mem Y (Q.val_le k n)⟩) h

theorem power_mem (t n j) : Q.monomial n (Pi.single j t) ∈ Q.forms t n := AddSubgroup.subset_closure ⟨_, by simp, rfl⟩

end Poly

structure Frame.Axis (F : Frame ι X H) where
  i : Dir
  r : ℕ
  Q : Poly ι X H F.n₀ r
  eq : F.dir i = Q.deg

variable (F) in abbrev Frame.first : F.Axis := ⟨.one, _, F.one, rfl⟩
variable (F) in abbrev Frame.second : F.Axis := ⟨.two, _, F.two, rfl⟩
variable (F) in abbrev Frame.fastAxis : F.Axis := ⟨.fast, _, F.fast, rfl⟩
variable (F) in abbrev Frame.slowAxis : F.Axis := ⟨.slow, _, F.slow, rfl⟩

theorem Frame.deg_by (i : Dir) (t n) : F.deg (i.by t) n = (t : ℝ) • F.dir i n := by
  rw [deg, Finset.sum_eq_single i] <;> simp +contextual

theorem Frame.deg_add (g e n) : F.deg (g + e) n = F.deg g n + F.deg e n := by simp [deg, add_smul, Finset.sum_add_distrib]

theorem convex_of {u v : P → ℝ} (h : IsConvex u) (e : v = u := by (try simp) <;> module) : IsConvex v := e ▸ h

theorem Frame.Tiny.add {a b} (h : F.Tiny a) (k : F.Tiny b) : F.Tiny (a + b) := fun _ p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ c =>
  ⟨convex_of (Divisors.add_mem c.1.1 c.2.1), convex_of (Divisors.add_mem c.1.2 c.2.2)⟩

theorem Frame.Tiny.near_add {a b} (h : F.Near g a) (k : F.Near e b) : F.Near (g + e) (a + b) := by
  rw [Near]; convert h.add k using 1; ext n : 1; simp [deg_add]; abel

variable (ι) in
structure Mult where
  q : ι → ℕ
  ν : ι → ℝ
  pos (n) : 0 < ν n
  le : ∃ C, ∀ n, q n ≤ C * ν n

section

variable {Y : X.Over} {M : Y.Mod H} (κ : Type) [Fintype κ]

theorem reach_power (a b s) : Model.reach (power M κ) a b s = Fintype.card κ * Model.reach M a b s := by
  have := Rk.pi (fun _ : κ => (mul M a b s).hom.range) fun _ => ⊥
  rw [← LinearMap.range_compLeft, Submodule.pi_univ_bot] at this
  exact (congrArg ENNReal.toReal this).trans (by simp [Model.reach])

theorem dim_power (a) : dim (power M κ) a = Fintype.card κ * dim M a := by rw [← Model.reach_one, reach_power, Model.reach_one]

theorem kernels_power {a v r} (h : Model.Over.Kernels M a v r) : Model.Over.Kernels (power M κ) a v (Fintype.card κ * r) := fun s m u => by
  rw [dim_power, reach_power, ← mul_add]; gcongr; exact h s m u

theorem isPlain_power (h : IsPlain M) : IsPlain (power M κ) := ⟨fun a => have := h.space a; inferInstanceAs (IsLat _ (κ → M.obj a)), fun a => by
  obtain ⟨n, f, z, k⟩ := h.isOver a
  let e := Fintype.equivFin (κ × Fin n)
  refine ⟨_, .pi fun i => .proj (e.symm i).2 ∘ₗ f ∘ₗ .proj (φ := fun _ => M.obj a) (e.symm i).1, ?_, fun c v => funext fun i => congrFun (k c _) _⟩
  refine nonpos_iff_eq_zero.1 ((Rk.mono (X' := .pi .univ fun _ => f.ker) (fun v m j _ => funext fun l => ?_) Submodule.pi_univ_bot.le).trans_eq ?_)
  exacts [by simpa using congrFun m (e (j, l)), (Rk.pi ..).trans (by simp [z])]⟩

omit [Fintype κ] in
theorem isRegular_power (h : IsRegular M) : IsRegular (power M κ) := fun g c => by
  have key {a} (v T j) : Model.koszul (Y.all.axes H) (power M κ) a v T j = Model.koszul (Y.all.axes H) M a (v · j) T := by
    rw [Model.block_apply, Model.block_apply]; exact Finset.sum_apply ..
  simpa using Model.good_iff_exact.2 (fun n v => ⟨fun z => by
    choose w e using fun j => (Model.good_iff_exact.1 (h.ray c) n (v · j)).1 (funext fun T => (key ..).symm.trans congr($z T j))
    exact ⟨fun T j => w j T, funext₂ fun T j => (key ..).trans (congrFun (e j) T)⟩, fun ⟨_, e⟩ => e ▸ Model.koszul_koszul (M := power M κ) _⟩) 0

end

namespace Stage

variable (E : Stage F) (m : Mult ι)

theorem isTame_pow : F.IsTame (fun n => m.ν n * E.unit n) fun n => power (E.M n) (Fin (m.q n)) := by
  obtain ⟨C, c⟩ := m.le
  obtain ⟨B, b⟩ := E.isTame.bounded
  obtain ⟨A, κ, p, t⟩ := E.isTame.tame
  have le n {x y : ℝ} (z : 0 ≤ x) (l : x ≤ y) : Fintype.card (Fin (m.q n)) * x ≤ C * m.ν n * y := by
    rw [Fintype.card_fin]; exact mul_le_mul (c n) l z ((Nat.cast_nonneg _).trans (c n))
  refine ⟨fun n => isPlain_power _ (E.isTame.plain n), fun n => isRegular_power _ (E.isTame.regular n), fun n ε p => ?_,
    ⟨C * B, b.mono fun n l => by rw [dim_power]; linarith [le n Model.dim_nonneg l]⟩, ⟨C * |A|, κ, p, t.mono fun n k θ i => ?_⟩, ?_⟩
  · obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (Fintype.card (Fin (m.q n)) : ℝ)
    exact (E.isTame.thick n δ q).imp fun _ k => ⟨k.1, (kernels_power _ k.2).mono l.le⟩
  · have := E.pos n; have := i.1
    exact (kernels_power _ ((k θ i).mono (r' := |A| * θ ^ κ * E.unit n) (by gcongr; exact le_abs_self A))).mono ((le n (by positivity) le_rfl).trans_eq (by ring))
  · refine squeeze_zero (fun n => div_nonneg Model.dim_nonneg (mul_pos (m.pos n) (E.pos n)).le) (fun n => ?_) (mul_zero C ▸ E.isTame.linear.const_mul C)
    rw [dim_power, div_le_iff₀ (mul_pos (m.pos n) (E.pos n))]; exact (le n Model.dim_nonneg le_rfl).trans_eq (by field_simp [(E.pos n).ne'])

abbrev pow : Stage F := ⟨E.Y, _, _, fun n => mul_pos (m.pos n) (E.pos n), E.isTame_pow m⟩

def form (x : F.Axis) {t} (f : ι → X.F) (h : ∀ n, f n ∈ x.Q.forms t n) : E.Scalar (x.i.by t) :=
  ⟨fun n => ⟨_, (x.Q.forms_mem _ (h n)).1⟩, fun n => by rw [F.deg_by, x.eq]; exact (x.Q.forms_mem _ (h n)).2⟩

def vertex (x : F.Axis) (t) (j : Fin (x.r + 1)) : E.Scalar (x.i.by t) := E.form x _ (x.Q.power_mem t · j)

variable {E}

def Endo.comp (u : E.Endo e) (v : E.Endo e') : E.Endo (e + e') := ⟨_, u.near.near_add v.near, fun n => (u.u n).comp (v.u n)⟩

def Endo.pow (u : E.Endo e) : (E.pow m).Endo e := ⟨_, u.near, fun n => (u.u n).pow _⟩

def Scalar.matrix (z : ∀ n, Fin (m.q n) → Fin (m.q n) → Subring.center (E.Y n).Ring) (e : Point) : (E.pow m).Endo e :=
  ⟨_, F.near_deg e, fun n => .matrix fun i j => .central _ _ ((E.Y n).all.cen (F.deg e n) (z n i j))⟩

def Sub.pow (N : E.Sub) : (E.pow m).Sub := fun n => GradedSubmodules.pow _ (N n)

theorem Sub.pow_mono : Monotone (Sub.pow (E := E) m) := fun _ _ h n a _ k j u => h n a (k j u)

def Part.pow : E.Part → (E.pow m).Part := Union.image (Sub.pow_mono m)

variable {m} in
def Sub.inner (m' : Mult ι) (N : (E.pow m).Sub) : ((E.pow m').pow m).Sub := fun n =>
  ⟨fun a => ⨅ j, ((N n).1 a).comap ((LinearMap.proj (φ := fun _ => (E.M n).obj a) j).compLeft _), fun _ b z _ h =>
    (Submodule.mem_iInf _).2 fun j => GradedSubmodules.act_mem (N n) ((Submodule.mem_iInf _).1 h j) b z⟩

theorem Sub.inner_mono (m' : Mult ι) : Monotone (Sub.inner (E := E) (m := m) m') := fun _ _ h n a => iInf_mono fun _ => Submodule.comap_mono (h n a)

variable {m} in
def Part.inner (m' : Mult ι) : (E.pow m).Part → ((E.pow m').pow m).Part := Union.image (Sub.inner_mono m m')

def fault {k : ℕ} (z : Fin k → E.Scalar e) (g : Point) (A N : E.Sub) : ℝ := limUnder F.𝒰 fun n =>
  letI a (T : Finset (Fin k)) := F.deg (g + T.card • e) n
  (∑ T, dim (GradedSubmodules.step (A n) (N n)) (a T) - 2 * Summit.Model.blockRank (GradedSubmodules.step (A n) (N n)) a a fun U T =>
    (Koszul.coef (fun j => (E.Y n).all.cen (F.deg e n) ((z j).1 n)) U T).1) / E.unit n

end Stage

open Stage

structure Stage.Images (W : Stage F) (g : Point) where
  {κ : Type}
  [nonempty : Nonempty κ]
  {e : κ → Point}
  u (k : κ) : W.Endo (e k)
  slow (k : κ) : e k .slow = 0
  lt (k : κ) (i : Dir) : e k i < g i

attribute [instance] Stage.Images.nonempty

def Stage.Images.part {W : Stage F} (U : W.Images g) : W.Part := ⨆ k, .principal ((U.u k).push ⊤)

structure Rounding (x : F.Axis) extends Mult ι where
  (e ℓ : ℚ≥0)
  e_le : e ≤ ℓ
  k (l : Fin (d + 1)) (n : ι) : Matrix (Fin (q n)) (Fin (q n)) X.F
  mem (l n i j) : k l n i j ∈ x.Q.forms e n

namespace Rounding

variable {x y : F.Axis} (K : Rounding x) (K' : Rounding y) (E : Stage F)

abbrev on : Stage F := E.pow K.toMult

def endo (l : Fin (d + 1)) : (K.on E).Endo (x.i.by K.e) := Scalar.matrix _ (fun n i j => ⟨_, (x.Q.forms_mem _ (K.mem l n i j)).1⟩) _

def rel : (K.on E).Sub := Finset.univ.sup fun l => (K.endo E l).push ⊤

def family : Family (K.on E) := ⟨K.rel E, x.i.by K.ℓ, fun e u => ∃ v : E.Endo e, v.pow _ = u, ⊥⟩

structure Covers {g₀ : Point} (g : Point) (U : (K.on E).Images g₀) (J : (K.on E).Part) : Prop where
  le : g₀ ≤ g
  isDef : (K.family E).Def g J
  near : gap g J (U.part ⊔ (K.family E).bot) = 0

def both : Family (K.on (K'.on E)) where
  base := K.rel _ ⊔ (K'.rel E).pow _
  low := x.i.by K.ℓ + y.i.by K'.ℓ
  Op e u := ∃ v : E.Endo e, (v.pow _).pow _ = u
  Atom g I := ∃ (J J₀ : (K.on E).Part) (g₀ δ : Point) (U : (K.on E).Images g₀), Part.inner K'.toMult J = I ∧ g₀ + δ = g ∧ 0 < δ .fast ∧ y.i.by K'.ℓ ≤ δ ∧
    K.Covers E g₀ U J₀ ∧ K.Covers E g U J

end Rounding

namespace Family

variable {W : Stage F} (𝒟 : Family W)

structure IsFine : Prop where
  scalar {e : Point} (z : W.Scalar e) : 𝒟.Op z.endo
  keeps {e : Point} {u : W.Endo e} : 𝒟.Op u → u.push 𝒟.base ≤ 𝒟.base
  plain {g : Point} {I : W.Part} : 𝒟.Def g I → (⟨⊥, 0, fun _ _ => True, ⊥⟩ : Family W).Def g I
  slow {g : Point} {I : W.Part} (t : ℚ≥0) : 𝒟.Def g I → 𝒟.Def (g + Dir.slow.by t) I
  gen {g : Point} (e : Point) : 𝒟.Has g → exc (g + e) 𝒟.bot (Stage.span e 𝒟.bot) = 0

def defect (u : W.Endo e) (g t : Point) (I J I' J' : W.Part) : ℝ :=
  exc (g + t) (𝒟.span t J ⊓ u.comap (𝒟.span t I')) (𝒟.span t I) + exc (g + t + e) (𝒟.span t J') (u.map (𝒟.span t J) ⊔ 𝒟.span t I')

structure Reg (x : F.Axis) (u : ℚ≥0) (C : ℝ) (D : ℚ≥0 → ℝ) where
  irr : Point → ℚ≥0 → W.Part → W.Part → ℝ
  nonneg (g : Point) (t : ℚ≥0) (I J : W.Part) : 0 ≤ irr g t I J
  chain {g : Point} {Y : ℕ → W.Part} {t : ℚ≥0} (R : ℕ) : t ≤ u → Monotone Y → (∀ j, 𝒟.Def g (Y j)) → ∑ j ∈ .range R, irr g t (Y j) (Y (j + 1)) ≤
    C * (∑ j ∈ .range R, 𝒟.kernel g (x.i.by u) (Y j) (Y (j + 1)) + 𝒟.kernel g (x.i.by u) (Y R) ⊤)
  compare {g e : Point} {I J I' J' : W.Part} {t : ℚ≥0} {f : W.Endo e} : e .slow = 0 → 𝒟.Op f → 𝒟.Def g I → 𝒟.Def g J → 𝒟.Def (g + e) I' → 𝒟.Def (g + e) J' →
    I ≤ J → I' ≤ J' → f.map I ≤ I' → f.map J ≤ J' → t ≤ u → 𝒟.defect f g (x.i.by t) I J I' J' ≤
      C * (𝒟.defect f g 0 I J I' J' + 𝒟.defect f g (x.i.by u) I J I' J' + irr g t I J + irr (g + e) t I' J')
  fault {g : Point} {I J : W.Part} {θ t : ℚ≥0} {η : ℝ} {A N : W.Sub} : 𝒟.Def g I → 𝒟.Def g J → I ≤ J → 0 < θ → t + (x.r + 1) * θ ≤ u → (∀ j ≤ x.r + 1, letI s := x.i.by (t + j * θ)
    gap (g + s) (.principal A) (𝒟.span s I) + gap (g + s) (.principal N) (𝒟.span s J) ≤ η) →
      Stage.fault (W.vertex x θ) (g + x.i.by t) A N ≤ D θ * (∑ j ∈ .range (x.r + 2), irr g (t + j * θ) I J + η)

def Slopes (x : F.Axis) : Prop := ∀ ⦃g I⦄, 𝒟.Def g I → exc g I 𝒟.bot ≤ (d + 1) * exc (g + x.i.by 1) (𝒟.span (x.i.by 1) I) 𝒟.bot ∧
  exc (g + x.i.by 1) ⊤ (𝒟.span (x.i.by 1) I) ≤ (d + 1) * exc g ⊤ I

structure IsReg (x : F.Axis) (C : ℚ≥0 → ℝ) (D : ℚ≥0 → ℚ≥0 → ℝ) : Prop where
  slopes : 𝒟.Slopes x
  reg {u} : 0 < u → u ≤ 1 → Nonempty (𝒟.Reg x u (C u) (D u))

end Family

end FormsAsCovers.Summit.Products.Lat
