import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.StandardLattices
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.BaseChange
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.SingleSiteAutomorphism

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub ValuedField HugePrime

variable {α ι κ μ : Type} [Fintype α] [Finite ι] [Finite κ] [Finite μ] {A S T : Set Site} {δ k r r' : ℝ}

theorem turn_graph {K : Lin} (ξ : K.Map Unit Unit) (X : K.Sub ι) : turn ξ.graph X = (each ξ ι).image X := by
  ext y
  simp only [turn, mem_pack, mem_packAlong, Lin.Map.mem_image]
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, mem_left.1 m (), funext fun i => by simpa [each, along] using congrFun (Lin.Map.rel_graph.1 (e i)) ()⟩,
    fun ⟨x, m, e⟩ => ⟨fun p => x p.1, mem_left.2 fun _ => m, fun i => Lin.Map.rel_graph.2 (by simp [← e, each, along])⟩⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  {W : AllFields τ L} {Φ : HugePrime Q W} [Φ.Bounds]

theorem exists_merged {M : Φ.Star.Mod ι} (m : ModOver Φ.bounded M) (z : core M = ⊥) (cT : T.Countable) (cS : S.Countable) (o : Lies Tᶜ M) :
    ∃ (u : Φ.Star.Map ι ι) (R : Φ.Star.Sub (ι ⊕ ι)) (t : Site), On Tᶜ u.graph ∧ u.ker = ⊥ ∧ (∀ Y, Lies (T ∪ S) Y → u.act Y = Y) ∧ Φ.bounded R ∧
      On (insert t S) R ∧ (sub R).relImage (ball 0) = u.act M := by
  obtain ⟨a, b, oa, rfl⟩ := exists_presentation Bounds.isValued m z cT o
  obtain ⟨t, n⟩ := (Set.ne_univ_iff_exists_notMem (T ∪ S)).1 fun e => Set.not_countable_univ (e ▸ cT.union cS)
  obtain ⟨Ξ, neutral, off, p, on⟩ := Φ.exists_merge (fun _ : Unit => b) (cT.union cS) n
  obtain ⟨ξ, rfl⟩ : ∃ ξ : L.Map Unit Unit, ξ.graph = Ξ := ⟨.ofGraph Ξ
    (top_unique fun x _ => mem_map_fst.2 ((p.auto.source x).2 (by simp))) (bot_unique fun y m => by
      simpa [funext_iff] using p.functional.le (show Sum.elim (0 : Unit → L.M) y ∈ Ξ ⊓ ker .fst from ⟨by simpa using m, by simp⟩)), by simp⟩
  have ker : ξ.ker = ⊥ := bot_unique fun x m => by
    simpa [funext_iff] using p.injective.le (show Sum.elim x (0 : Unit → L.M) ∈ ξ.graph ⊓ ker .snd from ⟨Lin.Map.rel_graph.2 (by simpa using m), by simp⟩)
  have bij : Function.Bijective ξ := ⟨(injective_iff_map_eq_zero ξ).2 fun x e => by simpa using ker.le (show x ∈ ξ.ker by simpa), fun y => (p.auto.target y).imp fun _ => Lin.Map.rel_graph.1⟩
  let e := Φ.diag.comp Φ.baseSubspaceEmb
  have eq : Φ.diag (Φ.old ξ.graph) = (e.onMap ξ).graph := e.map_graph
  have unit := (act_ball_eq_iff (a := e.onMap ξ) (a' := ((Φ.pow.isScalingEmbedding₂ one_pos).res.comp Φ.baseResidueEmb).onMap ξ)
    (show ValuedField.red (e.onMap ξ).graph = _ by rw [← eq, ← Hom.map_graph]; exact (IsScalingEmbedding.res_red ..).symm)).2 (Hom.onMap_bijective _ bij).2
  have mem : Φ.bounded (Φ.diag (Φ.old ξ.graph)) := Bounds.of_ht fun _ => neutral_iff_le.1 neutral
  replace off : On (T ∪ S)ᶜ (Φ.diag (Φ.old ξ.graph)) := by simpa using Φ.on_baseSubspace off
  replace bij := e.onMap_bijective bij
  rw [eq] at on mem off
  generalize e.onMap ξ = υ at on mem off bij unit
  have fix (Y : Φ.Star.Mod ι) (y : Lies (T ∪ S) Y) : (each υ ι).act Y = Y := by simpa [unit] using act_each υ (ball 0) Y
  refine ⟨each υ ι, _, t, hasMap_each (On.mono off (by simp)), ?_, fix, Class.turn _ mem b,
    On.mono (On.inter (on ()) (Class.turn (On Tᶜ) (On.mono off (by simp)) oa)) (by grind), ?_⟩
  · refine bot_unique fun x m => funext fun i => congrFun (bij.1 (a₁ := fun _ => x i) (a₂ := 0) (funext fun _ => ?_)) ()
    simpa [each, along] using congrFun (show each υ ι x = 0 by simpa using m) i
  · conv_lhs => rw [← fix (ball 0) (lies_ball ..), turn_graph, ← act_sub]
    have inj := (sub.onMap_bijective bij).1
    have app {ι : Type} [Finite ι] (x) : sub.onMap (each υ ι) x = fun i => sub.onMap υ (fun _ => x i) () := by simp [each, along, Function.comp_def]
    ext y
    simp only [mem_relImage, Lin.Sub.Rel, mem_act, exists_exists_and_eq_and, app]
    refine exists_congr fun x => and_congr_right fun _ => ⟨fun ⟨z, m, e⟩ => ?_, fun e => ⟨Sum.elim x (sub.onMap a x), sub.map_graph (f := a) ▸ Lin.Map.rel_graph.2 rfl, by ext (_ | _) <;> simp [← e]⟩⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, Sum.elim u v = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
    obtain rfl : u = x := funext fun i => congrFun (inj (funext fun _ => congrFun e (.inl i))) ()
    obtain rfl : sub.onMap a u = v := Lin.Map.rel_graph.1 (sub.map_graph (f := a) ▸ m)
    exact funext fun i => congrFun e (.inr i)

theorem Stable.exists_bounded {J : Φ.Star.Sub ι} (h : Stable T (ball 0) J r δ k (ball 0)) (c : T.Countable) (b : Φ.bounded J) (r0 : 0 ≤ r) (lt : r < r')
    (k0 : 0 < k) (d0 : 0 < δ) : ∃ M, ModOver Φ.bounded M ∧ Lies Tᶜ M ∧ ball k ≤ M ∧ M ≤ ball 0 ∧
      ∀ θ > 0, Stable T (ball 0) J r' (3 * r' * δ / (r' - r)) θ M := by
  rcases le_total 1 r' with r1 | r1
  · have := sub_pos.2 lt
    exact ⟨_, ModOver.ball_zero, lies_ball .., ball_le_ball k0.le, le_rfl, fun θ _ => stable_of_one_le r1 (by positivity)⟩
  obtain ⟨M, G, A, m, -, lo, hi, rfl, g, o, j, gen⟩ := h.exists_gens c b r0 lt r1 k0 d0
  exact ⟨M, m, by sites, lo, hi, fun θ p => stable_of_len c g o j ((len_sup_twist_le _ _ p.le).trans (by rw [mul_comm]; gcongr))⟩

theorem PencilOver.exists_semistable {B : Φ.Star.Mod κ} {J : Φ.Star.Sub (ι × κ)} {X : α → Φ.Star.Mod ι} (d : PencilOver Φ.bounded T B J X)
    (s : Semistable T B J r δ k X) (c : S.Countable) (j : On (T ∪ S) J) (x : ∀ a, Lies S (X a)) (r0 : 0 ≤ r) (lt : r < r') (k0 : 0 < k) (d0 : 0 < δ) :
    ∃ M, PencilOver Φ.bounded T B J M ∧ (∀ a, twist k (X a) ≤ M a ∧ M a ≤ X a) ∧ (∀ θ > 0, Semistable T B J r' (3 * r' * δ / (r' - r)) θ M) ∧
      ∃ t, ∀ a, ∃ R : Φ.Star.Sub (α × ι ⊕ ι), Φ.bounded R ∧ On (insert t S) R ∧ (sub R).relImage (ball 0) = M a := by
  obtain ⟨p, i⟩ := d.exists_in Bounds.isValued
  have pos := p.pos; have r1 := r0.trans lt.le; have := sub_pos.2 lt
  obtain ⟨M, m, o, lo, hi, h⟩ := ((p.semistable_iff r0 k0.le).1 s).exists_bounded p.countable (i.a.preimage (i.packed d.kernel)) (by positivity)
    (mul_lt_mul_of_pos_left lt pos) k0 (by positivity)
  rw [show 3 * (exc ⊤ p.C * r') * (exc ⊤ p.C * δ) / (exc ⊤ p.C * r' - exc ⊤ p.C * r) = exc ⊤ p.C * (3 * r' * δ / (r' - r)) by field_simp] at h
  have o' := Lies.act o p.on_a
  obtain ⟨u, R, t, off, ker, fix, b, on, e⟩ := exists_merged (ModOver.act i.a m) (by simp [core_eq_bot hi.within]) p.countable c o'
  have same := fix _ (Lies.inr (Class.pi _ x))
  replace lo := act_mono u (act_mono p.a lo)
  replace hi := act_mono u (act_mono p.a hi)
  rw [act_ball, p.act_a, act_twist, same] at lo
  rw [p.act_a, same, le_pi_iff_term] at hi
  refine ⟨term (u.act (p.a.act M)), ⟨d.countable, d.kernel, d.base, fun a => ⟨Class.map _ ⟨_, inferInstance, R, b, e⟩,
    Class.map _ (Lies.mono (Lies.act o' off) (by simp)), (hi a).trans_within (d.terms a).2.2⟩⟩, fun a => ⟨by simpa using twist_term_le lo a, hi a⟩,
    fun θ q => p.semistable ?_ (Lies.act o' off) r1 q.le, t, fun a => ⟨(relOfMat (.pull (a, ·))).relComp R, Class.relComp _ (Class.relOfMat _) b,
      Class.relComp _ (Class.relOfMat _) on, by simp [e, term]⟩⟩
  have on : On (T ∪ p.Q ∪ S) p.packed := (hasMap_each (On.inl p.on_b)).preimage ((hasMap_along (On.inl (On.inr p.packs.on_map))).image (by sites))
  have keep := preact_act u (sub p.packed)
  rw [fix _ (lies_sub.2 on), ker, Lax.map_bot, sup_bot_eq, preact_sub, sub_eq_sub_iff_eq] at keep
  rw [stable_act off (lies_ball ..) o' (by positivity) q.le, keep, stable_act p.on_a (lies_ball ..) o (by positivity) q.le]
  exact h θ q

end RankTwoForms.Integers.Frames
