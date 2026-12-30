import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PermutationMatrix
import Gln.GaussianModel.RankTwo.Leaf.Defs

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology RankTwoForms.Integers.Orbits Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q Z : Width τ} {κ κ' : Type} [Finite κ] [Finite κ']

theorem exists_tens (Φ : Frame W Q) (Ψ : Frame W Z) (d : Disjoint Φ.chart.sites Ψ.chart.sites) : ∃ G : Frame W (Q.mul Z), G.sites = Φ.sites ∪ Ψ.sites ∧
    (∀ {a : ∀ i, Matrix (Fin (Q i) × Fin (Z i)) (Fin (Q i) × Fin (Z i)) Fld}, Adic.Admissible a →
      (G.act fun i => ((a i).map datum.emb).reindex finProdFinEquiv finProdFinEquiv) = (W.wide datum.emb).act ((Φ.chart.tens Ψ.chart d).kernel a)) ∧
    ∀ {a b}, Entries Adm a → Entries Adm b → (G.act fun i => (a i ⊗ₖ b i).reindex finProdFinEquiv finProdFinEquiv) = Φ.act a * Ψ.act b := by
  let R := Φ.chart.tens Ψ.chart d
  let e := Q.split Z
  let C := R.comap fun i => (e i).toEmbedding
  have k {K : Type} [Zero K] (a : ∀ i, Matrix _ _ K) : C.kernel (fun i => (a i).submatrix (e i) (e i)) = R.kernel a := by
    ext i x y
    by_cases! h : ∃ u v, C.Links u v x y
    · obtain ⟨u, v, h⟩ := h; exact (h.kernel _).trans (Chart.Links.kernel (R := R) h a).symm
    · rw [Chart.kernel_eq_zero fun u v l => (h u v l).elim, Chart.kernel_eq_zero ((e i).surjective.forall₂.2 fun u v l => (h u v l).elim)]
  have one {Q} (F : Frame W Q) : W.rat.act (F.chart.kernel fun _ => 1) = 1 := (F.act_eq (Rat.castHom _) .one).symm.trans (by simpa using F.act_one)
  obtain ⟨G, c⟩ := Frame.exists_of_chart W C <| by
    have := W.rat.act_tens Φ.chart Ψ.chart d .one .one
    rw [← k] at this; simpa only [one, one_kronecker_one, submatrix_one_equiv, mul_one] using this
  refine ⟨G, by simp [Planes.Frame.sites, c, C, R], fun m => (G.act_eq datum.emb (m.submatrix (e ·) (e ·))).trans (by rw [c, k]), fun {a b} p q => ?_⟩
  obtain ⟨_, _, _, f, a', s, r⟩ := p.exists_admissible
  obtain ⟨_, _, _, g, b', t, u⟩ := q.exists_admissible
  obtain ⟨n, ⟨f, rfl⟩, g, rfl⟩ := ((Adm.eventually_layer f).and (Adm.eventually_layer g)).exists
  let φ := algebraMap (Motives.Fields.layer n) Qbar
  change (G.act fun i => (a i ⊗ₖ b i).submatrix (e i) (e i)) = _
  rw [Φ.act_congr p r, Ψ.act_congr q u, G.act_congr (b := fun i => (((a' i).map f ⊗ₖ (b' i).map g).submatrix (e i) (e i)).map φ)
    ((p.kronecker q fun _ _ => Adm.mul).submatrix ..) ((r.and u).mono fun _ h => by rw [h.1, h.2]; rfl), G.act_eq, c, k]
  · exact (Matrices.act_tens _ _ _ _ (s.map f) (t.map g)).trans (congrArg₂ _ (Φ.act_eq φ (s.map f)) (Ψ.act_eq φ (t.map g))).symm
  · exact ((s.map f).kronecker (t.map g)).submatrix ..

variable [Sheaves L] [Places L] (F : Far W) [Countable F.I]

variable (Q) in
abbrev width : Width F.scale := widthAlong F.𝒰 F.q (fun _ => Q) <| Q.poly.elim fun j h => (F.low.poly.pow j).mono (eventually_along.2 (.of_forall fun _ => h))

instance [h : Q.Linear] {hQ} : (widthAlong F.𝒰 F.q (fun _ => Q) hQ).Linear :=
  ⟨h.short.elim fun c h => ((Width.Linear.short (Q := F.low)).mul c).mono (eventually_along.2 (.of_forall fun _ => h))⟩

namespace IsLimit
variable {F} {Φ : Frame W Q} {Ψ : Frame W Z} {𝒜 : Ordinary (F.width Q) F.Integral F.K} {𝒜' : Ordinary (F.width Z) F.Integral F.K}

theorem exists_product (h : F.IsLimit (fun _ => Φ) 𝒜) (h' : F.IsLimit (fun _ => Ψ) 𝒜') (d : Disjoint Φ.chart.sites Ψ.chart.sites) :
    ∃ ℬ : Ordinary ((F.width Q).mul (F.width Z)) F.Integral F.K, ℬ.sites = Φ.sites ∪ Ψ.sites ∧ (𝒜.Widens ℬ.toActs ∧ 𝒜'.WidensRight ℬ.toActs) ∧
      (𝒜.res.Widens ℬ.res ∧ 𝒜'.res.WidensRight ℬ.res) ∧ ∀ {a : ∀ i, Matrix (Fin (Q i) × Fin (Z i)) (Fin (Q i) × Fin (Z i)) Fld}, Adic.Admissible a →
        (ℬ.res.act fun i => ((a i.2).map datum.emb).reindex finProdFinEquiv finProdFinEquiv).graph =
          ValuedField.red (F.limit.lim fun _ => ((W.wide datum.emb).act ((Φ.chart.tens Ψ.chart d).kernel a)).graph) := by
  obtain ⟨G, s, r, k⟩ := exists_tens Φ Ψ d
  obtain ⟨ℬ, b, t⟩ := F.exists_isLimit (F.width (Q.mul Z)).poly (fun _ => G) fun _ => s
  have m {x y} (p : Entries F.Integral x) (q : Entries F.Integral y) : Entries F.Integral fun i : F.scale =>
    (x i ⊗ₖ y i).reindex (finProdFinEquiv (m := Q i.2) (n := Z i.2)) (finProdFinEquiv (m := Q i.2) (n := Z i.2)) := (p.kronecker q fun _ _ => RingClosed.mul).submatrix ..
  have x : 𝒜.Widens (Z := F.width Z) ℬ.toActs := fun a e => Lin.Map.graph_injective <| (b.act (m e .one)).trans <| .trans (F.limit.lim_congr <|
    (entries_along.1 e).mono fun _ e => congrArg _ ((k e.adm .one).trans (by rw [Ψ.act_one, mul_one]))) (h.act e).symm
  have y : 𝒜'.WidensRight (Q := F.width Q) ℬ.toActs := fun a e => Lin.Map.graph_injective <| (b.act (m .one e)).trans <| .trans (F.limit.lim_congr <|
    (entries_along.1 e).mono fun _ e => congrArg _ ((k .one e.adm).trans (by rw [Φ.act_one, one_mul]))) (h'.act e).symm
  refine ⟨ℬ, t, ⟨x, y⟩, ⟨fun a e => Lin.Map.graph_injective ((ℬ.red_act (m e .one)).symm.trans (.trans (congrArg (ValuedField.red ·.graph) (x a e)) (𝒜.red_act e))),
    fun a e => Lin.Map.graph_injective ((ℬ.red_act (m .one e)).symm.trans (.trans (congrArg (ValuedField.red ·.graph) (y a e)) (𝒜'.red_act e)))⟩, fun a => ?_⟩
  have e := F.entries_integral_snd ((Entries.of_admissible datum.emb a).submatrix (Q.split Z ·) (Q.split Z ·))
  rw [← r a]
  exact (ℬ.red_act e).symm.trans (congrArg (ValuedField.red ·) (b.act e))

theorem exists_copy (h : F.IsLimit (fun _ => Φ) 𝒜) {S : Set Site} (c : S.Countable) : ∃ (g : Equiv.Perm Site) (𝒜' : Ordinary (F.width Q) F.Integral F.K)
    (ℬ : Ordinary ((F.width Q).mul (F.width Q)) F.Integral F.K), Disjoint (𝒜.sites ∪ S) 𝒜'.sites ∧ 𝒜'.sites = g '' 𝒜.sites ∧ ℬ.sites = 𝒜.sites ∪ 𝒜'.sites ∧
      (𝒜.Widens ℬ.toActs ∧ 𝒜'.WidensRight ℬ.toActs) ∧ (𝒜.res.Widens ℬ.res ∧ 𝒜'.res.WidensRight ℬ.res) ∧
        ∀ {a}, Entries F.Integral a → 𝒜'.res.act a = (perm g).toHom.onMap (𝒜.res.act a) := by
  obtain ⟨g, d⟩ := Site.exists_disjoint 𝒜.countable (𝒜.countable.union c)
  have s := h.sites (nonempty_of_neBot (F.𝒰 : Filter F.I)).some
  obtain ⟨𝒜', h', t⟩ := F.exists_isLimit (F.width Q).poly (fun _ => Φ.move g) fun _ => s ▸ Φ.sites_move g
  obtain ⟨ℬ, u, x, y, -⟩ := h.exists_product h' (Finset.disjoint_coe.1 (show Disjoint Φ.sites (Φ.move g).sites by rw [Φ.sites_move, s]; exact d.mono_left le_sup_left))
  refine ⟨g, 𝒜', ℬ, t ▸ d, t, by rw [u, t, Φ.sites_move, s], x, y, fun e => Lin.Map.graph_injective ?_⟩
  rw [← Hom.map_graph, ← 𝒜.red_act e, ← 𝒜'.red_act e, h.act e, h'.act e, ← Point.map_perm, ← ValuedLimit.lim_perm]
  simp only [Hom.map_graph]; rfl

end IsLimit

namespace Polys
variable {F} (P : F.Polys)

def line : Leaf.Polys τ F.K.Res where
  toActs := (old P.low).res
  faithful := P.isLimit_low.faithful
  sites := P.low.sites
  countable := P.low.countable
  «on» := (old P.low).on_res_act
  twice := by
    obtain ⟨g, 𝒜, ℬ, d, s, t, -, w, e⟩ := P.isLimit_low.exists_copy Set.countable_empty
    let ℬ' := old (Q := .mul (.N τ) (.N τ)) (hQ := (F.low.mul F.low).poly) ℬ
    exact ⟨g, ℬ'.res, by simpa [s] using d, fun a h => s ▸ t ▸ ℬ'.on_res_act h,
      fun a h => ⟨w.1 _ (F.entries_integral_snd h), (w.2 _ (F.entries_integral_snd h)).trans (e (F.entries_integral_snd h))⟩⟩

theorem sites_line : P.line.sites = P.low.sites := rfl

theorem oper_line (T) : P.line.oper κ κ' T = P.low.res.oper κ κ' fun i => T i.2 := rfl

theorem kernel_line (v α m) : P.line.kernel κ v α m = P.low.res.kernel κ v α m := rfl

theorem graph_act_line {a} (h : Entries Adm a) : (P.line.act a).graph = ValuedField.red (F.limit.lim fun _ => (P.frame.act a).graph) :=
  ((old P.low).red_act h).symm.trans (congrArg (ValuedField.red ·) (P.isLimit_low.graph_act_eq_lim_const h))

theorem graph_oper_line {T} (h : IsOper Adm T) : (P.line.oper κ κ' T).graph = ValuedField.red (F.limit.lim fun _ => (P.frame.oper κ κ' T).graph) :=
  ((old P.low).red_oper h).symm.trans (congrArg (ValuedField.red ·) (P.isLimit_low.graph_op_eq_lim_graph_op _ _ h.block))

end Polys
end RankTwoForms.Points.Far
