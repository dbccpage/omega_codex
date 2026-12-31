import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.FixedGridHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Lifts.TwistedSubquotientRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open Robustness.Values (convex_nsmul)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U U' U'' X Y : Generic.Part V} {a b c g h q top : Deg H} {s t : 𝕐.all.Alg H} {η : ℝ≥0∞}

def Nef (a : Deg H) : Prop := Grand.Limit.IsConvex a.1

theorem Nef.zero : Nef (0 : Deg H) := (convex P).Convex.zero_mem
theorem Nef.add (p : Nef a) (q : Nef b) : Nef (a + b) := Products.Rough.convex_add p q rfl
theorem Nef.times (p : Nef a) (n : ℕ) : Nef (n • a) := convex_nsmul p n
theorem Nef.smul (p : Nef a) (x : ℝ) (pos : 0 ≤ x := by positivity) : Nef (x • a) := Products.Rough.convex_smul p pos
theorem Nef.of (p : Nef a) (e : b = a := by module) : Nef b := e ▸ p
theorem Nef.gap (p : Nef a) (m n : ℕ) (l : n ≤ m := by omega) : Nef (m • a - n • a) := (p.times (m - n)).of (by rw [sub_nsmul _ l, sub_eq_add_neg])

def kern (U U' : Generic.Part V) (a b : Deg H) (s : 𝕐.all.Alg H) : ℝ≥0∞ := Rk ((U'.row b).comap (V.act a b s).hom) (U.row a)

def cokernelRank (U : Generic.Part V) (a b : Deg H) (s : 𝕐.all.Alg H) : ℝ≥0∞ := Rk ⊤ ((V.act a b s).hom.range ⊔ U.row b)

theorem act_mul (m : s ∈ 𝕐.all.deg H g) (e : a + g = b) (c t) : (V.act a c (t * s)).hom = (V.act b c t).hom ∘ₗ (V.act a b s).hom :=
  congrArg ModuleCat.Hom.hom (act_comp V (by rwa [← e, add_sub_cancel_left]) c t)

theorem keeps (U : Generic.Part V) (m : s ∈ 𝕐.all.deg H g) (e : a + g = b) : U.row a ≤ (U.row b).comap (V.act a b s).hom := U.keeps (by rwa [← e, add_sub_cancel_left])

theorem kern_mul (U') (m : s ∈ 𝕐.all.deg H g) (e : a + g = b) : kern U U'' a c (t * s) ≤ kern U' U'' b c t + kern U U' a b s := by
  rw [kern, act_mul m e, Submodule.comap_comp]; exact (Rk.triangle ..).trans (add_le_add (Rk.comap_le ..) le_rfl)

theorem cokernelRank_mul (m : s ∈ 𝕐.all.deg H g) (e : a + g = b) (k : U.row b ≤ (U'.row c).comap (V.act b c t).hom) : cokernelRank U' a c (t * s) ≤ cokernelRank U' b c t + cokernelRank U a b s := by
  refine (Rk.triangle ..).trans (add_le_add le_rfl ((Rk.sup_le_add ..).trans ((add_le_of_nonpos_right (Rk.eq_zero le_sup_right).le).trans
    ((Rk.mono (Submodule.map_top _).ge ?_).trans (Rk.map_le (V.act b c t).hom ..)))))
  rw [act_mul m e, Submodule.map_sup, LinearMap.range_comp]; exact sup_le_sup_left (Submodule.map_le_iff_le_comap.2 k) _

theorem balance (m : s ∈ 𝕐.all.deg H g) (e : a + g = b) : cokernelRank U a b s + Rk ⊤ (U.row a) = kern U U a b s + Rk ⊤ (U.row b) := by
  rw [← Rk.add_of_le le_top (keeps U m e), ← Rk.add_of_le (Z := U.row b) le_top (le_sup_right (a := (V.act a b s).hom.range)), Rk.sup_self, Rk.range_left, cokernelRank, kern]; ring

def hull (S : Set (Deg H)) (T : ∀ q, Submodule Kᵐᵒᵖ (V.obj q)) : Generic.Part V := ⟨fun a => ⨅ q ∈ S, ⨅ s ∈ 𝕐.all.deg H (q - a), (T q).comap (V.act a q s).hom, fun a b s m v l => by
  simp only [Submodule.mem_comap, Submodule.mem_iInf] at l ⊢
  exact fun q i t k => Set.mem_of_eq_of_mem congr($(act_comp V m q t) v).symm (l q i _ (mul_mem_sub m k))⟩

theorem mem_hull {S T} {v : V.obj a} : v ∈ (hull S T).row a ↔ ∀ q ∈ S, ∀ s ∈ 𝕐.all.deg H (q - a), (V.act a q s).hom v ∈ T q := by simp only [hull, Submodule.mem_comap, Submodule.mem_iInf]

def IsClean (U : Generic.Part V) (a b : Deg H) : Prop := ∃ s : Fin (d + 1) → Subring.center _, (∀ j, (s j).1 ∈ 𝕐.all.deg H (b - a)) ∧ ⨅ j, (U.row b).comap (V.act a b (s j)).hom ≤ U.row a

theorem rk_inf {s : Fin (d + 1) → _} {Z Z' T} (l : ∀ j, Z ≤ Submodule.comap (V.act a b (s j)).hom Z') : Rk Z (⨅ j, Submodule.comap (V.act a b (s j)).hom T) ≤ (d + 1) * Rk Z' T :=
  (Rk.iInf_le_sum ..).trans ((sum_le_sum fun j _ => (Rk.mono_left (l j)).trans (Rk.comap_le ..)).trans_eq (by simp))

theorem IsClean.le (k : IsClean U a b) {Z Z'} (l : ∀ s ∈ 𝕐.all.deg H (b - a), Z ≤ Submodule.comap (V.act a b s).hom Z') : Rk Z (U.row a) ≤ (d + 1) * Rk Z' (U.row b) :=
  k.elim fun _ k => (Rk.anti_right k.2).trans (rk_inf fun j => l _ (k.1 j))

theorem clean_hull {S T} (p : Nef (b - a)) (room : ∀ q ∈ S, Nef (q - b - d • (b - a))) : IsClean (hull (V := V) S T) a b := by
  obtain ⟨y, deg, skoda⟩ := (Robustness.Link.Wide.hasSkoda : HasSkoda (𝕐.all.rich H)) (b - a) p
  refine ⟨y, deg, fun v l => mem_hull.2 fun q i t m => ?_⟩
  obtain ⟨u, mem, rfl⟩ := skoda (q - b) (room q i) t (by rwa [sub_add_sub_cancel])
  exact Set.mem_of_eq_of_mem (Generic.act_sum ..) (Submodule.sum_mem _ fun j _ => Set.mem_of_eq_of_mem congr($(act_mul (V := V) (deg j) (add_sub_cancel a b) q (u j)) v)
    (mem_hull.1 ((Submodule.mem_iInf _).1 l j) q i _ (mem j)))

variable (V) in
def IsLean : Prop := ∀ ⦃a g : Deg H⦄, Nef g → Nef (a - d • g) → ∃ s : Fin (d + 1) → _, (∀ j, s j ∈ 𝕐.all.deg H g) ∧ Rk ⊤ (⨆ j, (V.act a (a + g) (s j)).hom.range) = 0

theorem IsLean.rank_row_le_pow_mul (k : IsLean V) (U : Generic.Part V) (p : Nef g) (room : Nef (a - d • g)) (n : ℕ) (e : a + n • g = b) : Rk ⊤ (U.row b) ≤ (d + 1) ^ n * Rk ⊤ (U.row a) := by
  subst e
  induction n with
  | zero => rw [zero_smul, add_zero]; simp
  | succ n ih =>
  obtain ⟨s, m, z⟩ := k (a := a + n • g) p (room.add (p.times n)).of
  rw [succ_nsmul, ← add_assoc]
  refine (Rk.triangle ..).trans ((add_le_of_nonpos_left z.le).trans ((Rk.iSup_le_sum ..).trans ((sum_le_sum fun j _ =>
    (Rk.range_left ..).trans_le ((Rk.anti_right (keeps U (m j) rfl)).trans ih)).trans_eq (by simp; ring))))

abbrev nefHull (U : Generic.Part V) (q : Deg H) := hull {c | Nef (c - q)} U.row

theorem le_nefHull : U ≤ nefHull U q := fun _ _ l => mem_hull.2 fun _ _ _ m => U.keeps m l

theorem nefHull_le (p : Nef (c - q)) : (nefHull U q).row c ≤ U.row c := fun _ l => by simpa using mem_hull.1 l c p 1 (sub_self c ▸ SetLike.one_mem_graded _)

theorem clean_nefHull (p : Nef a) (k : Nef (b - a)) (l : Nef (top - b)) : IsClean (nefHull U ((d + 1) • top)) a b := clean_hull k fun _ i => ((Nef.add i (l.times (d + 1))).add (p.times d)).of

variable [NeZero d] [Algebra ℚ Kᵐᵒᵖ]

theorem torsion_le {𝔸 : Axes (𝕐.all.deg H) d} (late : Nef (a + n • 𝔸.h - q)) (l : ∀ j < n, koszul 𝔸 (Y.mod X) (a + j • 𝔸.h) ≤ η) : Rk (Y.row a ⊓ (nefHull X q).row a) (X.row a) ≤ (d + 2) ^ n * η := by
  refine le_trans ?_ ((gauge_eq ..).ge.trans (gauge_torsion (A := 𝕐.all.rich H) (q := q) n late l))
  refine le_trans (Rk.mono (fun v m => ?_) (by simp [Generic.Part.proj, GrMod.homMk])) ((Rk.comap_le (X.proj.app a).hom ..).trans (Rk.map_le ((Y.map X.proj).row a).subtype ..))
  refine ⟨⟨_, v, m.1, rfl⟩, mem_torsion.2 fun c i t k => Subtype.ext ?_, rfl⟩
  exact (Products.Rough.hom_act (Y.map X.proj).ι (a := a) t ⟨_, v, m.1, rfl⟩).trans ((Products.Rough.hom_act X.proj t v).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (mem_hull.1 m.2 c i t k)))

variable (U top n η) in
structure IsShort : Prop where
  nef : Nef top
  pos : η ≠ 0 ∧ η ≠ ⊤
  size : (d + 1) * Rk ⊤ (U.row top) ≤ n * η

namespace IsShort
variable (k : IsShort n U top η) (p : Nef a) (l : Nef (top - a))
include k

local notation "𝐔" => nefHull U ((d + 1) • top)

section
include p l

omit [NeZero d] [Algebra ℚ Kᵐᵒᵖ] in
theorem len_le : Rk ⊤ ((𝐔).row a) ≤ n * η := ((clean_nefHull p l Nef.zero.of).le (Z' := ⊤) fun _ _ => le_rfl).trans ((mul_le_mul_right (Rk.anti_right (le_nefHull top)) _).trans k.size)

theorem exists_kern (cv : Nef g) (small : Nef (top - ((d + 1) * (n + 1)) • g)) : ∃ z : Subring.center _, z.1 ∈ 𝕐.all.deg H g ∧ kern 𝐔 𝐔 a (a + g) z ≤ (d + 1) * η := by
  have zero (b) : (torsion (𝕐.all.rich H) ((d + 1) • top) (𝐔).quot).row b = ⊥ := eq_bot_iff.2 <| (Submodule.mkQ_surjective _).forall.2 fun v z => (Submodule.Quotient.mk_eq_zero _).2 <|
    mem_hull.2 fun c i t m => nefHull_le i ((Submodule.Quotient.mk_eq_zero _).1 ((Products.Rough.hom_act (𝐔).proj t v).trans (mem_torsion.1 z c i t m)))
  refine (exists_central (A := 𝕐.all.rich H) (V := (𝐔).quot) (a := a) (q := (d + 1) • top) (k := n) (ε := η) Robustness.Link.Wide.hasSkoda cv ?_
    (((l.add small).add (k.nef.gap d 1 (NeZero.pos d))).of (b := (d + 1) • top - a - ((d + 1) * (n + 1)) • g))).imp fun z => .imp_right fun le => le.trans' ?_
  · rw [elen_eq_top_bot, gauge_eq, add_one_mul]
    exact ((Rk.top_bot_quotient _).trans_le (k.len_le p l)).trans_lt (ENNReal.lt_add_right (ENNReal.mul_ne_top (by simp) k.pos.2) k.pos.1)
  rw [lost, zero, zero, gauge_eq]
  exact (Rk.mono (fun v m => (Products.Rough.hom_act (𝐔).proj z.1 v).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 m)) (Submodule.ker_mkQ _).le).trans (Rk.comap_le ((𝐔).row a).mkQ ..)

theorem kern_le (cv : Nef g) (small : Nef (top - ((d + 1) * (n + 1)) • g)) (m : s ∈ 𝕐.all.deg H g) (e : a + g = b) : kern 𝐔 𝐔 a b s ≤ cokernelRank 𝐔 a b s + (d + 1) * η := by
  subst e
  obtain ⟨z, deg, le⟩ := k.exists_kern p l cv small
  by_cases fin : cokernelRank 𝐔 a (a + g) s = ⊤; · simp [fin]
  refine ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 ((balance m rfl).symm.trans_ne (ENNReal.add_ne_top.2
    ⟨fin, ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) k.pos.2) (k.len_le p l)⟩))).2 ?_
  grw [← balance m rfl, ← le, add_assoc, ← balance deg rfl]; exact add_le_add le_rfl le_add_self

end

set_option maxHeartbeats 800000 in
theorem exists_onto (lean : IsLean V) {A : ℕ} (pos : 0 < n ∧ 0 < A) (cv : Nef g) (small : Nef (h - (2 * (d + 1) * (n + 1)) • g)) (e : top = A • h) :
    ∃ z : Subring.center _, z.1 ∈ 𝕐.all.deg H g ∧ ∀ ⦃a b⦄, a + g = b → Nef (b - h) → Nef (top - b) → cokernelRank 𝐔 a b z ≤ (d + 1) ^ (2 * d * A) * (((d + 1) ^ 2 + 1) * η) := by
  have half : Nef (h - (2 * n) • g) := (small.add (cv.times (2 * d * (n + 1) + 2))).of
  have ch : Nef h := (half.add (cv.times (2 * n))).of
  have low : Nef (top - h) := e ▸ (ch.gap A 1).of
  obtain ⟨z, deg, le⟩ := k.exists_kern ch low cv ((low.add small).add (cv.times ((d + 1) * (n + 1)))).of
  obtain ⟨r, er⟩ : ∃ r : ℕ → Deg H, ∀ i, r i = h - n • g + i • g := ⟨_, fun _ => rfl⟩
  have step (i) : r i + g = r (i + 1) := by rw [er, er]; module
  have nef (i) : Nef (r i) := er i ▸ (half.add (cv.times (n + i))).of
  have early {i} (l : i ≤ n) : Nef (h - r i) := er i ▸ (cv.gap n i).of
  have sum (j) (l : j ≤ n) : ∑ i ∈ range j, cokernelRank 𝐔 (r i) (r (i + 1)) z ≤ j * ((d + 1) * ((d + 1) * η)) + Rk ⊤ ((𝐔).row (r j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
    have : kern 𝐔 𝐔 (r j) (r (j + 1)) z ≤ (d + 1) * kern 𝐔 𝐔 h (h + g) z := (clean_nefHull (nef j) (early (by omega)) low).le fun s m v i => Submodule.mem_comap.2 <| Submodule.mem_comap.2 <|
      Set.mem_of_eq_of_mem (act_central z deg m (step j) v) (keeps 𝐔 (a := r (j + 1)) (b := h + g) m (by rw [← step]; abel) i)
    grw [sum_range_succ, ih (by omega), add_assoc, add_comm (Rk _ _), balance deg (step j), this, le]; exact le_of_eq (by push_cast; ring)
  obtain ⟨i, mem, less⟩ := ENNReal.exists_le_of_sum_le (g := fun _ => ((d + 1) ^ 2 + 1) * η) (nonempty_range_iff.2 pos.1.ne')
    ((sum n le_rfl).trans ((add_le_add le_rfl (k.len_le (nef n) (low.add (early le_rfl)).of)).trans_eq (by simp; ring)))
  refine ⟨z, deg, fun a b eq p l => ?_⟩
  let I : Generic.Part V := ⟨fun a => (image V z deg).row a ⊔ (𝐔).row a, fun _ _ _ m =>
    sup_le (((image V z deg).keeps m).trans (Submodule.comap_mono le_sup_left)) (((𝐔).keeps m).trans (Submodule.comap_mono le_sup_right))⟩
  have same {a b} (e : a + g = b) : cokernelRank 𝐔 a b z = Rk ⊤ (I.row b) := by obtain rfl := eq_sub_of_add_eq e; rfl
  have d0 := NeZero.pos d; have A0 := pos.2
  grw [← less, same eq, same (step i)]
  exact lean.rank_row_le_pow_mul I ((p.add (early (i := i + 1) (mem_range.1 mem))).smul (2 * d * A)⁻¹) ((((l.add (nef (i + 1))).smul (2 * A)⁻¹).add ((half.smul 2⁻¹).add (cv.times (i + 1)))).of
    (by rw [e, er]; match_scalars <;> field_simp <;> ring)) _ (by match_scalars <;> field_simp <;> ring)

end IsShort
end FormsAsCovers.Summit.Prime.Rays.Edge
