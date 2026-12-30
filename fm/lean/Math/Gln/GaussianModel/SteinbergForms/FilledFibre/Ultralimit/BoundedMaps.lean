import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.OperatorLimits
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Maass.Reduction.ValuationRanks.Valuations
open SteinbergRankThree (Bop)
open SteinbergRankThree.Limit (Scaled)
variable {I ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {θ : I → ℝ} {V : ValuedProd 𝒰 K θ} {S : Set Site} {s t : ℝ}

section
variable {L : Lin} [Tensor L] [ValuedField L]

private theorem add_eq {L : Lin} (f g : L.Map ι κ) : f + g = (Lin.Map.ofMat (.fst + .snd)).comp ((f.prod g).comp (.ofMat (.pair 1 1))) := by
  ext; simp

theorem act_le_ball_add {a : L.Map ι κ} {M} (h : a.act (ball 0) ≤ ball t) (l : M ≤ ball s) : a.act M ≤ ball (s + t) := by
  grw [l, act_ball, h]; simp

theorem on_scalarMap (S : Set Site) (t : ℝ) : On S (scalarMap t : L.Map ι ι).graph := by
  have : On S (scalarGraph t : L.Sub _) := ⟨∅, by simp, by simp, fun g _ => perm_scalarGraph g t⟩
  simp only [graph_scalarMap, scalarRel]; in_class

theorem act_ball_eq_map {a : L.Map ι κ} (h : a.act (ball 0) ≤ ball 0) : a.act (ball 0) = (lat a.graph).map .snd := by
  rw [IsScalingEmbedding.lat_map_snd, ← act_eq_relImage, inf_eq_left.2 h]

end

variable (𝒰 θ) in
structure Tame (a : ∀ i, (K i).Map ι κ) : Prop where
  sites : HasLim fun i => (a i).graph
  le : ∃ t, ∀ᶠ i in 𝒰, (a i).act (ball 0) ≤ ball (t * θ i)

variable (V) in
structure Tends (a : ∀ i, (K i).Map ι κ) (b : V.K.Map ι κ) : Prop extends Tame 𝒰 θ a where
  lim : V.lim (fun i => (a i).graph) = b.graph

variable {a a' : ∀ i, (K i).Map ι κ} {b b' : V.K.Map ι κ}

theorem hasValue_iff [HasLim fun i => (a i).graph] : HasValue V.point.toSpec (ultralimitMap 𝒰 a) b ↔ V.lim (fun i => (a i).graph) = b.graph := by
  rw [HasValue, ← ultralimit_graph]; rfl

theorem Tame.of_on (c : S.Countable) (o : ∀ i, On S (a i).graph) (h : ∀ᶠ i in 𝒰, (a i).act (ball 0) ≤ ball (t * θ i)) : Tame 𝒰 θ a :=
  ⟨.of_on c o, t, h⟩

namespace Tends

theorem unique (h : Tends V a b) (k : Tends V a' b') (e : ∀ᶠ i in 𝒰, a i = a' i) : b = b' := by
  have := h.sites; have := k.sites
  exact Lin.Map.graph_injective (h.lim ▸ k.lim ▸ V.lim_congr (e.mono fun _ => congrArg _))

theorem congr (h : Tends V a b) (e : ∀ i, a i = a' i) : Tends V a' b := funext e ▸ h

theorem ofMat (m : Mat ι κ) : Tends V (fun _ => .ofMat m) (.ofMat m) :=
  ⟨⟨inferInstance, 0, .of_forall fun i => by simpa using map_le_ball m le_rfl⟩, by simp [Lin.Map.graph_ofMat]⟩

theorem one : Tends V (fun i => (1 : (K i).Map ι ι)) 1 := by
  have e {L : Lin} : (Lin.Map.ofMat 1 : L.Map ι ι) = 1 := by ext; simp
  simpa only [e] using ofMat (V := V) (1 : Mat ι ι)
theorem zero : Tends V (fun i => (0 : (K i).Map ι κ)) 0 := by
  have e {L : Lin} : (Lin.Map.ofMat 0 : L.Map ι κ) = 0 := by ext; simp
  simpa only [e] using ofMat (V := V) (0 : Mat ι κ)

theorem comp {c : ∀ i, (K i).Map κ μ} {d} (k : Tends V c d) (h : Tends V a b) : Tends V (fun i => (c i).comp (a i)) (d.comp b) := by
  have := h.sites; have := k.sites
  obtain ⟨⟨s, p⟩, t, q⟩ := And.intro h.le k.le
  refine ⟨⟨inferInstance, s + t, ?_⟩, hasValue_iff.1 (by rw [ultralimitMap_comp]; exact (hasValue_iff.2 k.lim).comp (hasValue_iff.2 h.lim))⟩
  filter_upwards [p, q] with i p q
  rw [act_comp, add_mul]; exact act_le_ball_add q p

theorem add (h : Tends V a b) (k : Tends V a' b') : Tends V (fun i => a i + a' i) (b + b') := by
  have := h.sites; have := k.sites
  have : HasLim fun i => (a i + a' i).graph := by simp only [add_eq, Lin.Map.graph_comp, Lin.Map.graph_prod]; infer_instance
  have e : ultralimitMap 𝒰 (fun i => a i + a' i) = ultralimitMap 𝒰 a + ultralimitMap 𝒰 a' := Lin.Map.graph_injective <| by
    rw [← ultralimit_graph]; simp [add_eq, Lin.Map.graph_comp, Lin.Map.graph_prod]
  obtain ⟨⟨s, p⟩, t, q⟩ := And.intro h.le k.le
  refine ⟨⟨this, ?_⟩, hasValue_iff.1 (e ▸ (hasValue_iff.2 h.lim).add (hasValue_iff.2 k.lim))⟩
  obtain l | l := Ultrafilter.eventually_or.1 (.of_forall (f := (𝒰 : Filter I)) fun i => le_total (s * θ i) (t * θ i))
  · exact ⟨s, by filter_upwards [p, q, l] with i p q l; grw [act_add_le, p, q, ← l, sup_idem]⟩
  · exact ⟨t, by filter_upwards [p, q, l] with i p q l; grw [act_add_le, p, q, ← l, sup_idem]⟩

theorem neg (h : Tends V a b) : Tends V (fun i => -a i) (-b) := by
  have e {L : Lin} (x : L.Map ι κ) : (Lin.Map.ofMat (-1 : Mat κ κ)).comp x = -x := by ext; simp
  simpa only [e] using (ofMat (-1 : Mat κ κ)).comp h

protected theorem sub (h : Tends V a b) (k : Tends V a' b') : Tends V (fun i => a i - a' i) (b - b') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {α : Type*} (s : Finset α) {a : α → ∀ i, (K i).Map ι κ} {b : α → _} (h : ∀ j ∈ s, Tends V (a j) (b j)) :
    Tends V (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, b j) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons j s _ k => simp only [Finset.sum_cons]; exact (h j (by simp)).add (k fun j m => h j (by simp [m]))

protected theorem perm (h : Tends V a b) (g) : Tends V (fun i => (perm g).onMap (a i)) ((perm g).onMap b) := by
  have := h.sites
  have s : HasLim fun i => ((perm g).onMap (a i)).graph := by simp only [← Hom.map_graph]; exact HasLim.perm g
  refine ⟨⟨s, h.le.imp fun t l => l.mono fun i l => by simpa [move_act] using (move g).mono l⟩, ?_⟩
  · simp only [← Hom.map_graph, ← h.lim]; exact V.lim_perm ..

protected theorem «on» (h : Tends V a b) (o : ∀ᶠ i in 𝒰, On S (a i).graph) : On S b.graph := have := h.sites; h.lim ▸ V.on_lim o

protected theorem scalarMap (v : Scaled V) (s : ℝ) : Tends V (fun i => (scalarMap (s * θ i) : (K i).Map ι ι)) (scalarMap s) := by
  have o (i) : On ∅ (scalarGraph (s * θ i) : (K i).Sub _) := ⟨∅, by simp, by simp, fun g _ => perm_scalarGraph g _⟩
  have := HasLim.of_on Set.countable_empty o
  have t : Tame 𝒰 θ fun i => (scalarMap (s * θ i) : (K i).Map ι ι) := .of_on (t := s) Set.countable_empty (fun _ => on_scalarMap ..) (by simp)
  have := t.sites
  refine ⟨t, eq_of_le_of_rk_le ?_ (V.le_rk_lim (by simp [Lin.Map.rk_graph, -graph_scalarMap]))⟩
  conv_rhs => rw [graph_scalarMap, scalarRel, v.scalar]
  refine fun x m => mem_inter.2 fun j => V.lim_le_comap (X := fun i => (scalarMap (s * θ i) : (K i).Map ι ι).graph) (.of_forall fun i y m => ?_) m
  rw [graph_scalarMap] at m; exact mem_inter.1 m j

end Tends

theorem Tame.exists_integral (p : ∀ᶠ i in 𝒰, 0 < θ i) (l : HasLim fun i => (a i).graph) (h : ∀ᶠ i in 𝒰, (a i).act (ball 0) ≤ ball 0) :
    ∃ b, Tends V a b ∧ b.act (ball 0) ≤ ball 0 := by
  obtain ⟨z, k⟩ := V.exists_point_res p
  have n : rk ((red (V.lim fun i => (a i).graph)).comap .inr) ≤ 0 := by
    grw [← z.rk_eq, z.comap_le, k, ← ultralimit_comap]
    exact rk_ultralimit_le (h.mono fun _ => pol_le_iff.2)
  obtain ⟨b, v⟩ := exists_value (x := V.point.toSpec) (a := ultralimitMap 𝒰 a) (by grw [← n, ← red.comap_le, red.rk_eq, pol, ← ultralimit_graph]; rfl)
  rw [hasValue_iff] at v
  exact ⟨b, ⟨⟨l, 0, by simpa⟩, v⟩, pol_le_iff.1 (by rwa [v] at n)⟩

variable (v : Scaled V)
include v

theorem exists_tends_le (l : HasLim fun i => (a i).graph) (h : ∀ᶠ i in 𝒰, (a i).act (ball 0) ≤ ball (t * θ i)) :
    ∃ b, Tends V a b ∧ b.act (ball 0) ≤ ball t := by
  let u i : (K i).Map κ κ := (scalarMap (t * θ i)).inv (scalarMap_bijective _)
  have e i : (scalarMap (t * θ i)).comp ((u i).comp (a i)) = a i := by rw [← Lin.Map.comp_assoc, Lin.Map.comp_inv]; rfl
  have := (Tends.scalarMap (ι := κ) v t).sites
  have : HasLim fun i => (u i).graph := by simp only [u, Lin.Map.graph_inv]; infer_instance
  obtain ⟨b, k, d⟩ := Tame.exists_integral (V := V) (a := fun i => (u i).comp (a i)) (.of_forall v.pos) inferInstance <| h.mono fun i h => by
    rw [← act_le_act_iff (scalarMap_bijective (t * θ i)).1, ← act_comp, e]; simpa
  exact ⟨_, ((Tends.scalarMap v t).comp k).congr e, by simpa using (twist t).mono d⟩

theorem Tame.exists_tends (h : Tame 𝒰 θ a) : ∃ b, Tends V a b := let ⟨_, l⟩ := h.le; (exists_tends_le v h.sites l).imp fun _ => And.left

theorem Tends.act_le (h : Tends V a b) (l : ∀ᶠ i in 𝒰, (a i).act (ball 0) ≤ ball (t * θ i)) : b.act (ball 0) ≤ ball t :=
  let ⟨_, k, r⟩ := exists_tends_le v h.sites l; k.unique h (by simp) ▸ r

theorem Tends.exists_le (h : Tends V a b) : ∃ t, b.act (ball 0) ≤ ball t := h.le.imp fun _ => h.act_le v

theorem Tends.tendsto_len_sup {c : ∀ i, (K i).Map μ κ} {d} (h : Tends V a b) (k : Tends V c d) (s : ℝ) :
    Tendsto (fun i => len ((a i).act (ball 0)) ((c i).act (ball 0) ⊔ ball (s * θ i)) / θ i) 𝒰 (𝓝 (len (b.act (ball 0)) (d.act (ball 0) ⊔ ball s))) := by
  obtain ⟨⟨t₁, p⟩, t₂, q⟩ := And.intro h.le k.le
  obtain ⟨t, l₁, l₂, l⟩ := ((eventually_ge_atTop (-t₁)).and ((eventually_ge_atTop (-t₂)).and (eventually_gt_atTop (-s)))).exists
  have w {M : ∀ i, (K i).Mod κ} {r} (l : -r ≤ t) (p : ∀ᶠ i in 𝒰, M i ≤ ball (r * θ i)) : ∀ᶠ i in 𝒰, (scalarMap (t * θ i)).act (M i) ≤ ball 0 :=
    p.mono fun i p => by
      have : 0 ≤ t * θ i + r * θ i := by nlinarith [v.pos i]
      grw [p, act_scalarMap, twist_ball, ← this]
  replace p := w l₁ p; replace q := w l₂ q
  simp only [← act_comp] at p q
  replace h := (Tends.scalarMap v t).comp h; replace k := (Tends.scalarMap v t).comp k
  have := h.sites; have := k.sites
  have r := V.tendsto_len (.of_forall v.pos) (s := t + s) (fun i => ((scalarMap (t * θ i)).comp (a i)).graph)
    (fun i => ((scalarMap (t * θ i)).comp (c i)).graph) .snd .snd (by linarith)
  obtain ⟨_, x⟩ := h.exists_le v
  have e {L : Lin} [Tensor L] [ValuedField L] {f : L.Map ι κ} {g : L.Map μ κ} {t} (s) (p : ((scalarMap t).comp f).act (ball 0) ≤ ball 0)
      (q : ((scalarMap t).comp g).act (ball 0) ≤ ball 0) :
      len ((lat ((scalarMap t).comp f).graph).map .snd) ((lat ((scalarMap t).comp g).graph).map .snd ⊔ ball (t + s)) =
        len (f.act (ball 0)) (g.act (ball 0) ⊔ ball s) := by
    have : f.act (ball 0) ≲ ball 0 := ⟨t, by simpa using p⟩
    rw [← act_ball_eq_map p, ← act_ball_eq_map q, ← len_twist t (f.act (ball 0)) (g.act (ball 0) ⊔ ball s)]; simp
  rw [h.lim, k.lim, e s (h.act_le v (by simpa using p)) (k.act_le v (by simpa using q))] at r
  refine r.congr' ?_
  filter_upwards [p, q] with i p q
  rw [add_mul, e _ p q]

theorem Tends.tendsto_len (h : Tends V a b) (s : ℝ) :
    Tendsto (fun i => len ((a i).act (ball 0)) (ball (s * θ i)) / θ i) 𝒰 (𝓝 (len (b.act (ball 0)) (ball s))) := by
  simpa using h.tendsto_len_sup v (Tends.zero (ι := ι)) s

theorem Tends.eq_zero_iff (h : Tends V a b) : b = 0 ↔ ∀ s, Tendsto (fun i => len ((a i).act (ball 0)) (ball (s * θ i)) / θ i) 𝒰 (𝓝 0) := by
  refine ⟨fun e s => by simpa [e] using h.tendsto_len v s, fun k => ?_⟩
  obtain ⟨t, x⟩ := h.exists_le v
  have w : b.act (ball 0) ≲ ball t := .of_le x
  have : b.act (ball 0) ≤ ⊥ := le_of_forall_le_sup_ball fun s => by
    simpa using le_of_len (by within) (tendsto_nhds_unique (h.tendsto_len v s) (k s)).le
  have : b.image ⊤ = ⊥ := by simpa using span.mono this
  ext1 x; exact mem_bot.1 (this ▸ Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)

end SteinbergForms.Filling
