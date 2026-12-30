import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.BasisLimit
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.MonomialGeneration

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open SteinbergRankThree (Bop)
open Filling.Divisor (std)
open Model (RationalModelWeight wt)
open Model.Const (Nearly constant height_limit sites_constant)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {V : ValuedPow 𝒰 1 K}
  {sc : SteinbergRankThree.Limit.Scaled V} {L : (constant Y sc).Limit} {σ : Scales} {Q : Common fun _ : Unit => σ.chart Y} {N : Nearly Y} {C k₀ : SubField K} {k : SubField V.K}
  {U : Set Site} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem IsBasis.exists_section {π} {ψ : V.K.Map ι κ} (h : IsBasis k U π ψ) (o : On Uᶜ π.graph) (scalar : k (scalarMap 1 : V.K.Map ι ι).graph) :
    ∃ g : V.K.Map κ ι, g.act (ball 0) ≤ ball 0 ∧ On Uᶜ g.graph ∧ ψ.comp g = π ∧ ∀ {α : Type} [Fintype α] (f : V.K.Map α κ) (Z), π.comp f = f → k Z →
      exc ⊤ Z ≤ rk π.range → Z ≤ (ψ.copair ((scalarMap 1).comp f)).ker → k (g.comp f).graph := by
  obtain ⟨b, ⟨kb, ob, ib⟩, r, onto⟩ := h.out
  obtain ⟨c, i, e⟩ := SteinbergRankThree.exists_comp_of_act_le onto
  have le : π.range ≤ ψ.image b.range := by simpa using span.mono onto
  have inj : b.range ⊓ ψ.ker = ⊥ := (eq_of_le_of_rk_le bot_le (by rw [rk_bot]; linarith [ψ.rk_exact b.range, rk_mono le])).symm
  have iff z x : b (c z) = x ↔ x ∈ b.range ∧ ψ x = π z := by
    have m : b (c z) ∈ b.range := Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩
    exact ⟨fun h => h ▸ ⟨m, congr($e z)⟩, fun h => sub_eq_zero.1 (Lin.Sub.mem_bot.1 (inj.le <| Lin.Sub.mem_inf.2 ⟨sub_mem m h.1, Lin.Map.mem_preimage.2 (by simp [h.2, ← e])⟩))⟩
  refine ⟨b.comp c, comp_le ib i, ?_, e, fun {α _} f Z fix kZ rZ l => ?_⟩
  · have := h.on
    rw [show (b.comp c).graph = b.range.comap .snd ⊓ ψ.graph.relSymm.relComp π.graph by
      ext x; rw [Lin.Map.mem_graph, Lin.Map.comp_apply, iff, Lin.Sub.mem_inf, ← Sum.elim_comp_inl_inr x]
      exact and_congr (by simp [-Lin.Map.mem_image]) (show _ ↔ Lin.Sub.Rel .. by simp [Function.comp_def])]
    unfold relComp relSymm; sites
  obtain rfl := eq_of_le_of_rk_le l (by
    have a := (ψ.copair ((scalarMap 1).comp f)).rk_exact ⊤
    have m : π.range ≤ (ψ.copair ((scalarMap 1).comp f)).range :=
      le.trans (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨Sum.elim x 0, trivial, by simp⟩))
    rw [top_inf_eq] at a; rw [excess_of_ge₂ le_top] at rZ; linarith [rk_mono m])
  convert Class.inf k.toClass (Class.comap (f := .snd) _ (Class.HasMap.image kb (Class.top _)))
    (Class.HasMap.preimage (.pair (.comp scalar (.ofMat .snd)) (.ofMat (-.fst))) kZ) using 1
  ext x
  rw [Lin.Map.mem_graph, Lin.Map.comp_apply, Lin.Map.comp_apply, iff, ← Lin.Map.comp_apply π, fix]
  simp [-Lin.Map.mem_image, scalar_comm ψ, ← Pi.neg_def, add_neg_eq_zero, (scalarMap_bijective 1).1.eq_iff]

theorem exists_inverse (sc : SteinbergRankThree.Limit.Scaled V) : ∃ z : V.K.Map κ κ, (∀ f : V.K.Map κ κ, z.comp f = f.comp z) ∧
    ∀ {ι : Type} [Fintype ι] {a : K.Map ι κ} {b}, Filling.Tends V (fun _ => (scalarMap 0).comp a) b → Filling.Tends V (fun _ => a) (z.comp b) := by
  obtain ⟨z, t⟩ := Canonical.Limit.exists_limit sc (a := fun _ => (scalarMap 0 : K.Map κ κ).inv (scalarMap_bijective 0)) fun _ => by
    nth_rw 1 [show ball 0 = (scalarMap 0 : K.Map κ κ).act (ball 0) by simp, ← act_comp]; simp
  have e := (t.comp (Tends.scalarMap sc 0)).unique .one (by simp)
  refine ⟨z, fun f => Lin.Map.ext fun x => ?_, fun h => (t.comp h).congr fun _ => by ext; simp⟩
  obtain ⟨x, rfl⟩ := (scalarMap_bijective 0).2 x
  simp [scalar_comm f, show ∀ x, z (scalarMap (K := V.K) 0 x) = x from fun x => congr($e x)]

open Model.Const in
theorem Source.hasBases (src : Source Q) (ground : Cover.Rational.Ground C k₀) (le : Q.k ≤ C.preimage (Q.emb ()))
    (near : ∀ {ε f}, N.Near ε f → Q.NearMap ε fun _ y => Bop.val (f y)) (lim : ∀ {ι : Type} [Finite ι] {X : ℕ → K.Sub ι}, (∀ i, C (X i)) → k (V.lim X))
    (R : Model.Rationals L.toFibre) (ring : R.ring ≤ ring L N) : R.HasBases k := fun A U cA sub cU dU on => by
  have := (cA.insert 1).to_subtype
  let W := {v : RationalModelWeight // ∀ i, 0 < v i}
  let B := {x : W × W × (insert 1 A : Set _) // L.Integral (wt n x.2.1 - wt n x.1) x.2.2}
  have mem : ∀ f ∈ insert 1 A, f ∈ R.ring ∧ Off L.sites f := Set.forall_mem_insert.2 ⟨⟨one_mem _, .one⟩, fun f m => ⟨sub m, fun y => On.compl (on f m y) dU⟩⟩
  have acts (a : B) : L.Acts (wt n a.1.1) (wt n a.1.2.1) a.1.2.2 := ⟨a.2.mem, (mem _ a.1.2.2.2).2⟩
  have one D := Frames.Acts.one (Y := L.toFrames) (le_refl D)
  have diagram : Diagram L N U (fun a : B => a.1.1) (·.1.2.1) (fun w i => w.1 i) L.dim (L.dim_eq 0) (fun w => L.act (wt n w) (wt n w) 1)
      fun a => L.act (wt n a.1.1) (wt n a.1.2.1) a.1.2.2 := by
    choose z comm tends using fun E => exists_inverse (κ := Fin (L.dim (std n E))) sc
    have pass {α β} [Finite α] [Finite β] E {a : V.K.Map β _} {f : V.K.Map α β} {d b} (e : a.comp f = Lin.Map.comp d b) :
        ((z E).comp a).comp f = d.comp ((z E).comp b) := by rw [Lin.Map.comp_assoc, e, ← Lin.Map.comp_assoc, comm]; rfl
    refine ⟨fun _ E => (z E).comp (L.gauss.jet _ _), (·.1.2.2), fun w i => Rat.cast_pos.2 (w.2 i), fun w => L.tends_act (t := 0) (a := 1) (by simp)
      (fun _ => ⟨by simpa [← Frames.List.integral_iff, Fibre.integral_iff] using Forms.Integral.one, .one⟩) (one _) (.of_forall fun _ => Goes.one),
      fun _ E => tends E (L.tends_jet _ fun _ => height_std ..), fun a => ⟨ring (mem _ a.1.2.2.2).1, a.2, by simpa [sites_constant] using (acts a).off⟩,
      fun a => L.act_le a.2 (acts a).off, (acts · |>.one_comp), 
      fun a E => pass E (L.gauss.jet_act _ a.2.mem (acts a).off), fun w v v₀ => ?_⟩
    choose u u₀ l using fun i => exists_pos_rat_lt (lt_min (v₀ i) (Rat.cast_pos.2 (w.2 i)))
    obtain ⟨α, _, g, h, gen⟩ := R.exists_generators (w := w) (Y.countable.union cU) (sites_constant.trans_subset le_sup_left) u₀ fun i => mod_cast (l i).le.trans inf_le_right
    refine ⟨α, ‹_›, g, fun j => ⟨ring (h j).1, widen (h j).2.1 (sub_le_self _ (Divisor.std_nonneg fun i => Rat.cast_nonneg.2 (u₀ i).le)), (h j).2.2⟩, fun E => ?_⟩
    rw [← L.gauss.jet_one le_rfl, ← Lin.Map.comp_assoc, act_comp, act_one_ball']
    refine act_le_iff.2 (gen.trans (Finset.sup_le fun j m => act_le_iff.1 (Finset.le_sup_of_le m ?_)))
    have small : (fun i => (u i : ℝ)) ≤ v := fun i => (l i).le.trans inf_le_left
    have e := pass E <| L.gauss.jet_act (std n E) (h j).2.1.mem ((h j).2.2.mono (sites_constant.trans_subset le_sup_left))
    refine ((act_comp ..).symm.trans congr(Lin.Map.act $e (ball 0))).trans_le ((act_comp ..).trans_le (act_mono _ ?_))
    rw [← L.gauss.jet_one (D := wt n u) (std_mono small), ← Lin.Map.comp_assoc, act_comp]; exact act_mono _ ((act_one_le small).trans (lat_le_ball _))
  obtain ⟨ψ, basis, ker⟩ := diagram.exists_limit src ground le near cU (sites_constant (L := L) ▸ dU) (fun w => ⟨⟨(w, w, ⟨1, by simp⟩), by simpa using .one⟩, rfl⟩) lim
  have scalar m : k (scalarMap 1 : V.K.Map (Fin m) _).graph := (Tends.scalarMap (ι := Fin m) sc 1).lim ▸ lim fun _ => by
    rw [graph_scalarMap]; exact Class.inter _ fun _ => Class.comap _ (ground.scalar _)
  choose g ig og inv rat using fun w => (basis w).exists_section (On.mono ((one _).on (S := ∅) fun _ => .one) (by simpa using dU.subset_compl_right)) (scalar _)
  have all v p : ∃ (x : V.K.Map (Fin (L.dim (wt n v))) (Fin (L.dim (wt n v) + 1))) (y : V.K.Map (Fin (L.dim (wt n v) + 1)) (Fin (L.dim (wt n v)))),
      x = g ⟨v, p⟩ ∧ y = ψ ⟨v, p⟩ := ⟨_, _, rfl, rfl⟩
  choose! x y ex ey using all
  refine ⟨_, x, y, fun v p => ?_⟩
  rw [ex v p, ey v p]
  refine ⟨ig ⟨v, p⟩, (basis ⟨v, p⟩).le, og ⟨v, p⟩, (basis ⟨v, p⟩).on, inv ⟨v, p⟩, fun w l f m int => ?_⟩
  have q i := (p i).trans_le (l i)
  rw [ex w q]
  let a : B := ⟨(⟨v, p⟩, ⟨w, q⟩, ⟨f, .inr m⟩), int⟩
  obtain ⟨Z, kZ, rZ, l⟩ := ker a
  exact rat ⟨w, q⟩ ((L.act _ _ f).comp (ψ ⟨v, p⟩)) Z congr(Lin.Map.comp $((acts a).one_comp) _) kZ rZ
    (l.trans_eq (congrArg (fun f => ((ψ ⟨w, q⟩).copair f).ker) (Lin.Map.ext fun _ => scalar_comm ..)))

end SteinbergForms.Canonical.PairedFactors
