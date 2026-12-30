import Gln.GaussianModel.RankTwo.Points.Levels.Statement
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.TestAtPlace
import Gln.GaussianModel.Foundations.Motives.Reductions.LocalVolume
import Gln.GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Reduction Lin.Sub
open Set hiding mem_inter
open GaussianFoundations.Sheaf (box)
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {a θ s : ℝ} {t t' : κ → ℝ} (f : Mat ι κ) (X : L.Sub ι)

def length (v : L.Place) (t : κ → ℝ) (f : Mat ι κ) (X : L.Sub ι) : ℝ := -locVol v (fun i => -Sum.elim (0 : ι → ℝ) t i) (X.map (.pair (1 : Mat ι ι) f))

@[simp] theorem length_perm (g) : length v t f (perm g X) = length v t f X := by simp only [length, ← Hom.map_map, locVol_perm]

@[simp] theorem length_zero : length v 0 f X = 0 := by simp [length]

theorem abs_length_sub_le (h : ∀ k, |t k - t' k| ≤ a) : |length v t f X - length v t' f X| ≤ Nat.card κ * a := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  grw [length, length, ← Real.dist_eq, dist_neg_neg, dist_locVol_le]
  simpa [neg_add_eq_sub, abs_sub_comm] using Finset.sum_le_sum (s := .univ) fun k _ => h k

theorem length_eq (p : 0 < a) (m : ∀ k, t k ∈ Icc 0 a) : length v t f X = a * exc ((redAt v a X).map f) (box fun k => twistAt v a (t k)) := by
  have h := rk_redAt_inf_box (v := v) (t := Sum.elim (0 : ι → ℝ) t) (X.map (.pair (1 : Mat ι ι) f)) p (Sum.rec (fun _ => ⟨le_rfl, p.le⟩) m)
  have e : (box fun i => twistAt v a (Sum.elim (0 : ι → ℝ) t i)).comap (.pair (1 : Mat ι ι) f) = (box fun k => twistAt v a (t k)).comap f := by
    ext; simp [twistAt_eq_top p]
  rw [redAt_graph, ← map_inf_comap, e, rk_map_eq (by simp +contextual [funext_iff]), rk_map_eq (by simp +contextual [funext_iff]),
    Reduction.rk_inf_comap, Spec.rk_eq] at h
  unfold length; linarith

theorem rk_comap_inl_add {L : Lin} [Ranked L] (G : L.Sub (ι ⊕ κ)) : rk (G.comap .inl) + rk (G.map .snd) = rk G := by
  rw [← rk_exact .snd G, ← rk_map_eq (f := (.inl : Mat ι (ι ⊕ κ))) (by simp [funext_iff]), ← top_inf_eq (comap ..), map_inf_comap, inf_comm]
  congr 3; ext x; simp [funext_iff, eq_comm]; exact fun _ => ⟨_, fun _ => rfl⟩

variable {V : L.Div} (n : Numbers V) (o : 0 < ord V v)
include o

theorem rk_redAt_scalar (p : 0 < θ) (z : 0 ≤ s) : θ * rk ((redAt v (ord V v * θ) (Scalars.val (n.toFun s)).graph).map .snd) = max (θ - s) 0 := by
  rw [← testAt_eq_redAt n.nonneg o p, mul_testAt, intervalIntegral.integral_of_le p.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc (g := (Ici s).indicator 1) fun b m => by
      rw [mul_comm, n.order o m.1]; by_cases h : b < s <;> simp [h, indicator, ← not_lt]]
  simp [MeasureTheory.integral_indicator_one, show Ici s ∩ Icc 0 θ = Icc s θ by ext; grind]

theorem keeps_scalar (p : 0 < θ) (z : 0 ≤ s) : Keeps (redAt v (ord V v * θ)) .fst (Scalars.val (n.toFun s)).graph := by
  have h : pol (val v) (Scalars.val (n.toFun s)) ≤ 0 := by
    obtain rfl | z := z.eq_or_lt
    exacts [by simpa [n.ne_zero] using n.mul_le o 0 0, ((n.powers o).zero z).pol_eq.le]
  grw [Keeps, ← testAt_eq_redAt n.nonneg o p, ← rk_val_le_testAt, rk_le_card]; rw [pol_eq] at h; linarith

theorem ker_scalar (p : 0 < θ) (z : 0 ≤ s) :
    (redAt v (ord V v * θ) (Scalars.val (n.toFun s)).graph).comap .inl = twistAt v _ (ord V v * max (θ - s) 0) := by
  have a := mul_pos o p
  refine (eq_of_le_of_rk_le ?_ ?_).symm
  · obtain rfl | z' := z.eq_or_lt
    · simp [twistAt_eq_bot a, p.le]
    have h : IsLayer (ord V v * θ) (ord V v * max (θ - s) 0) (ord V v * min θ s) :=
      ⟨by positivity, by positivity, by rw [← mul_add]; gcongr; grind⟩
    have b : (redAt v (ord V v * min θ s) (Scalars.val (n.toFun s)).graph).map .snd = ⊥ := by
      simpa [(lt_min p z').ne'] using rk_redAt_scalar n o (lt_min p z') z
    have l := (layerAt_le_iff v h (Z := (redAt v _ (Scalars.val (n.toFun s)).graph ⊓ (twistAt v _ (ord V v * max (θ - s) 0)).pow _).map .snd) (Z' := ⊥)).1 <| by
      rw [layerAt_map v h _ inf_le_right, layerAt_inf_top, layerAt_redAt, b]; exact bot_le
    rw [twistAt_eq_bot a (t := _ + _) (by rw [← mul_add]; gcongr; grind)] at l
    have r := rk_redAt_inf_twistAt (v := v) (a := ord V v * θ) (Scalars.val (n.toFun s)).graph (ord V v * max (θ - s) 0)
    generalize redAt v (ord V v * θ) (Scalars.val (n.toFun s)).graph = G, twistAt v (ord V v * θ) (ord V v * max (θ - s) 0) = T at l r ⊢
    have zero {x} (m : x ∈ G ⊓ T.pow _) : Mat.inl.app (Mat.fst.app x) = x := by
      have := l ⟨⟨x, m, rfl⟩, pow_le_comap T .snd m.2⟩
      simpa [funext_iff, eq_comm] using this
    rw [← eq_of_le_of_rk_le (a := (G ⊓ T.pow _).map .fst) (b := T) (map_le_iff.2 (inf_le_right.trans (by simpa using pow_le_comap T (.fst : Mat (Unit ⊕ Unit) _))))
      (by rw [rk_map_eq fun x m e => by rw [← zero m, e, map_zero], r]; simp)]
    rintro _ ⟨x, m, rfl⟩; rw [Lin.Sub.mem_comap, zero m]; exact m.1
  · have := rk_comap_inl_add (redAt v (ord V v * θ) (Scalars.val (n.toFun s)).graph)
    rw [rk_twistAt _ (by positivity) (by gcongr; grind), ← rk_redAt_scalar n o p z, ← mul_assoc, mul_div_cancel_left₀ _ a.ne']
    simp at this; linarith

open Points.Levels in
theorem testAt_scaledGraph (p : 0 < θ) {d : κ → ℝ} (z : 0 ≤ d) :
    ord V v * θ * testAt V v θ .snd (scaledGraph n d f X) = length v (fun k => ord V v * max (θ - d k) 0) f X := by
  let r := redAt (L := L) v (ord V v * θ)
  let G := (r X).comap .fst ⊓ inter fun k => (r (Scalars.val (n.toFun (d k))).graph).comap (.prod ((Mat.pull fun _ => k).comp f) (.pull fun _ => k))
  have l : r (scaledGraph n d f X) ≤ G := le_inf (r.le_comap inf_le_left) fun _ m => mem_inter.2 fun k => r.le_comap (X := scaledGraph n d f X) (fun _ h => mem_inter.1 h.2 k) m
  have h₁ : rk X ≤ rk (r (scaledGraph n d f X)) := by
    grw [r.rk_eq, ← rk_map_le .fst (scaledGraph ..)]
    exact rk_mono fun x m => ⟨Sum.elim x fun k => Scalars.val (n.toFun (d k)) (fun _ => f.app x k) (), by simpa [scaledGraph, Lin.Map.mem_graph], by simp⟩
  have h₂ : rk G ≤ rk X := by
    rw [← r.rk_eq X, ← rk_map_eq (f := .fst) (X := G) fun x m e => ?_]
    · exact rk_mono (map_le_iff.2 inf_le_left)
    replace e : (fun i => x (.inl i)) = 0 := by simpa using e
    ext (i | k); exact congrFun e i
    have := (keeps_scalar n o p (z k)).inf_ker.ge ⟨mem_inter.1 m.2 k, by simp [e, funext_iff]⟩
    rw [show (Scalars.val (n.toFun (d k))).graph ⊓ ker .fst = ⊥ from le_bot_iff.1 fun x m => by
      have e : (fun i => x (.inl i)) = 0 := by simpa using m.2
      simpa [Lin.Map.mem_graph, e, funext_iff, eq_comm, fun i => congrFun e i] using m.1] at this
    simpa using congrFun (mem_bot.1 (r.map_bot.le this)) (.inr ())
  have e : G.comap .inl = r X ⊓ (box fun k => twistAt v _ (ord V v * max (θ - d k) 0)).comap f := by
    simp only [← ker_scalar n o p (z _)]; ext; simp [G]; exact fun _ => Iff.rfl
  have := rk_comap_inl_add G
  rw [e, Reduction.rk_inf_comap, r.rk_eq] at this
  rw [length_eq _ _ (mul_pos o p) fun k => ⟨by positivity, by gcongr; exact max_le (sub_le_self _ (z k)) p.le⟩, testAt_eq_redAt n.nonneg o p,
    eq_of_le_of_rk_le l (h₂.trans h₁)]
  congr 1; linarith [rk_mono l]

end RankTwoForms.Square.Mirror
