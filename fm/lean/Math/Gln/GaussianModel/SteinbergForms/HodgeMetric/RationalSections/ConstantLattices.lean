import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.GeneralSubmodules
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling
open SteinbergRankThree (Bop)
open Filling.Divisor (volume)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} (v v' : Y.Vertex) {D E F : Filling.Divisor n} {e : Y.Pt → Bop K} {s t α β : ℝ}

variable {v} in
theorem lead_reads {A M} (h : v.Reads E A M) (l : s < t) : rk (lead s M) ≤ rk (Y.frame E) * v.mean (fun y => rk (lead t (A y))) ∧
    rk (Y.frame E) * v.mean (fun y => rk (lead s (A y))) ≤ rk (lead t M) := by
  constructor <;> refine le_of_mul_le_mul_left ?_ (sub_pos.2 l) <;> rw [mul_left_comm, ← Weight.const_mul _ _ (t - s)]
  · exact (mul_rk_lead_le _ l.le).trans ((h.len_eq s t).trans_le (mul_le_mul_of_nonneg_left (v.mean.mono fun _ => le_mul_rk_lead _ l.le) (rk_nonneg _)))
  · exact (mul_le_mul_of_nonneg_left (v.mean.mono fun _ => mul_rk_lead_le _ l.le) (rk_nonneg _)).trans ((h.len_eq s t).ge.trans (le_mul_rk_lead _ l.le))

def onFrame (F : Filling.Divisor n) (p q : Bop K) (Z : K.Sub (Fin (Y.dim F))) (t : ℝ) : ℝ :=
  gens (twist t ((Y.act F F fun _ => p).act (v.lattice F))) ((Y.act F F fun _ => q).act (v.lattice F) ⊔ sub Z)

def onList (e : Y.Pt → Bop K) (p q : Bop K) (t : ℝ) : ℝ := v.mean fun y => gens (twist t p.lattice) (q.lattice ⊔ sub (Bop.val (e y)).range)

theorem onFrame_onList {p q : Bop K} (m : e ∈ Y.forms D) (o : Off Y.sites e) (op : p.On Y.sitesᶜ) (oq : q.On Y.sitesᶜ) (F) (l : s < t) :
    letI Z := (v.jet F F).preimage ((v.onJets F e).image (v.jets F))
    rk (Y.frame F) * onList v e p q t ≤ onFrame v F p q Z s ∧ onFrame v F p q Z t ≤ rk (Y.frame F) * onList v e p q s := by
  have h := lead_reads (.preact (.sup (.act (.ball (v := v.toList) (E := F) 0) (Y.const_mem q) fun _ => oq) (.act .top m o)) (Y.const_mem p) fun _ => op) l
  have a (t) : onList v e p q t = 1 - v.mean fun y => rk (lead t ((Bop.val p).submodulePreimage ((Bop.val q).act (ball 0) ⊔ (Bop.val (e y)).act ⊤))) := by
    simp only [onList, Bop.lattice, ← act_ball, gens_act_eq, gens_ball, ← act_sub]; simp
  have b (t) : onFrame v F p q ((v.jet F F).preimage ((v.onJets F e).image (v.jets F))) t = rk (Y.frame F) - rk (lead t (sub (v.jets F) ⊓
      (v.onJets F fun _ => p).submodulePreimage ((v.onJets F fun _ => q).act (twist 0 (lat (v.jets F))) ⊔ (v.onJets F e).act (sub (v.jets F))))) := by
    rw [onFrame, ← preact_sub, ← preact_sup_act, ← gens_act_eq, act_twist, v.act_jet (.const op), v.act_jet (.const oq), v.onto le_rfl, ← gens_twist (v.height F - t),
      act_twist, twist_twist, twist_twist, sub_add_cancel, add_neg_cancel, twist_zero, gens_act_eq, gens_lat]
    simp only [lead, Hom.map_inf, ← preact_twist, Hom.map_sup, act_sub, twist_sub, act_twist, twist_twist, twist_zero, v.rk_jets, inf_comm, show v.height F - t + -v.height F = -t by ring]
  simp only [a, b]; constructor <;> linarith [h.1, h.2]

theorem onList_le (m : e ∈ Y.forms D) (p q : Bop K) (h : v'.lattice (D + E) ≤ twist (-α) (v.lattice (D + E))) (k : v.lattice (D + E) ≤ twist (-β) (v'.lattice (D + E)))
    (l : α + β < t) : volume (D + E) * onList v' e p q t ≤ volume (D + E) * onList v e p q 0 + (volume (D + E) - volume E) * v.rank e := by
  wlog o : Off Y.sites e ∧ p.On Y.sitesᶜ ∧ q.On Y.sitesᶜ
  · obtain ⟨y⟩ := v.mean.nonempty
    obtain ⟨g, o⟩ := Y.exists_off_family Y.countable (b := ![e, fun _ => p, fun _ => q]) fun j => by
      fin_cases j; exacts [⟨_, m⟩, ⟨_, Y.const_mem p⟩, ⟨_, Y.const_mem q⟩]
    have same (v : Y.Vertex) (t) : onList v (g • e) (g • p) (g • q) t = onList v e p q t := v.mean.congr fun y => by
      rw [← gens_move g (twist t p.lattice)]; simp only [← Bop.span_lattice, Pi.smul_apply, Bop.lattice_perm, move_twist, Hom.map_sup, move_sub, span_move]
    simpa [same] using this v v' (Y.perm_mem g m) (g • p) (g • q) h k l ⟨o 0, o 1 y, o 2 y⟩
  obtain ⟨o, op, oq⟩ := o
  suffices rk (Y.frame (D + E)) * onList v' e p q t ≤ rk (Y.frame (D + E)) * onList v e p q 0 + (rk (Y.frame (D + E)) - rk (Y.frame E)) * v.rank e from
    le_of_mul_le_mul_left (by simp only [Y.rk_frame] at this; linarith) Y.unit_pos
  have acts : Y.Acts E (D + E) e := .of_mem m o
  generalize D + E = F at *
  obtain ⟨θ, θ₀, small⟩ := exists_between (sub_pos.2 l)
  have le (v : Y.Vertex) : (Y.act E F e).range ≤ (v.jet F F).preimage ((v.onJets F e).image (v.jets F)) := by
    rw [← Lin.Map.image_le_iff, Lin.Map.range, ← Lin.Map.image_comp, v.jet_act _ acts.1 o, Lin.Map.image_comp]; gcongr; exact v.range_le ..
  have bdd {p : Bop K} (o : p.On Y.sitesᶜ) : (Y.act F F fun _ => p).act (v.lattice F) ≲ lat (Y.frame F) :=
    (v.act_within (.const o)).trans (.inf (v.lattice_le_sub F).within (v.bounded F))
  have cmp : onFrame v' F p q ((v'.jet F F).preimage ((v'.onJets F e).image (v'.jets F))) (β + θ + α) ≤ onFrame v F p q (Y.act E F e).range θ := by
    rw [onFrame, onFrame, ← gens_twist β (twist θ _)]
    refine gens_mono (by grw [h]; simp [twist_twist]) ?_ (by within [bdd op])
    rw [Hom.map_sup]; exact sup_le_sup (by grw [k]; simp [twist_twist, twist_zero]) (by simpa only [twist_sub, sub_le_sub_iff_le] using le v')
  grw [(onFrame_onList v' m o op oq F (show β + θ + α < t by linarith)).1, cmp, ← (onFrame_onList v m o op oq F θ₀).2]
  refine (gens_sup_sub_le (R := Y.frame F) (by within [bdd op, bdd oq]) _ _).trans (add_le_add le_rfl ?_)
  rw [excess_of_ge₂ (le_inf (acts.image_le _) (le v)), ← v.rk_jet inf_le_left, sub_mul, ← v.rk_onJets m o]
  exact sub_le_sub (rk_mono (Lin.Map.image_le_iff.2 inf_le_right)) (v.le_rk_act acts)

end SteinbergForms.Cover.Rational
