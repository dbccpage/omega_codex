import Gln.GaussianModel.RationalPoints.Isotropic.SymmetryBreaking
import Gln.GaussianModel.Foundations.Classes.LinearEmbeddings

namespace GaussianFoundations.Points.Isotropic
open Galois Lin.Sub MeasureTheory
variable {L L' : Lin} [Ranked L] [Ranked L'] {ι T U : Type} [Finite ι] [MeasurableSpace T] [MeasurableSpace U] {K : Class L} (φ : PartialRankEmbedding K L')
  {u : Label L T} {v : Label L' T} {X : L.Sub ι}

open Label in
theorem inv_matrix {I : Type} {g : Label L (Matrix I I ℂ)} (h : ∀ a b, (entry g a b).Inv X) : g.Inv X := by
  have key {T : Type} [MeasurableSpace T] {w : Label L (I → T)} (h : ∀ i, (w.map (· i)).Inv X) : w.Inv X := by
    refine fun _ => measurable_induction (P := (w.Cuts · X)) pi_generate ?_ (by simp [cuts_iff]) (fun _ _ => .compl) (fun _ _ => .union)
      fun W V k h e q => (cuts_iff h).2 <| ge_of_tendsto' ((tendsto_const_nhds.inf_nhds (tendsto_powSub (w.tendsto k h e))).sup_nhds
        (tendsto_const_nhds.inf_nhds (tendsto_powSub (w.tendsto_compl k h e)))) fun n => (cuts_iff (k n)).1 (q n)
    rintro _ ⟨i, V, m, rfl⟩; simpa [Cuts, m] using h i V m
  exact key (T := I → ℂ) fun a => key fun b =>
    (Label.map_map g (f := (· a)) (g := (· b)) (k := .of_eval fun _ => measurable_entry ..) (l := by fun_prop)).symm ▸ h a b

structure Sends (u : Label L T) (v : Label L' T) : Prop where
  mem : u.In K
  eq (V : Set T) : φ (u V) = v V

theorem exists_sends (h : u.In K) : ∃ v, Sends φ u v := by
  obtain ⟨w, rfl⟩ := u.exists_image K.emb fun V => ⟨K.toLin _ (h V), rfl⟩
  exact ⟨w.image φ.toEmb, h, fun _ => rfl⟩

theorem exists_sent (h : v.In φ.range) : ∃ u, Sends φ u v := by
  obtain ⟨w, rfl⟩ := v.exists_image φ.toEmb fun V => let ⟨_, m, q⟩ := h V; ⟨K.toLin _ m, q⟩
  exact ⟨w.image K.emb, fun _ => K.incl_mem _, fun _ => rfl⟩

namespace Sends
variable {φ} (h : Sends φ u v)
include h

theorem map {f : T → U} {m} : Sends φ (u.map f m) (v.map f m) :=
  let ⟨w, k⟩ := exists_sends φ (h.mem.map (k := m)); Label.ext (u := w) (v := v.map f m) (fun V x => by simp [← k.eq, x, h.eq]) ▸ k

theorem law : v.law = u.law := Measure.ext fun V m => (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 <|
  (v.rk_eq m).symm.trans (by rw [← h.eq, φ.rk_eq (h.mem V)]; exact u.rk_eq m)

theorem inv_iff (x : K X) : v.Inv (φ X) ↔ u.Inv X := by
  have y V := K.inf x (K.pow (h.mem V))
  simp only [Label.inv_iff, ← φ.le_iff x (K.sup (y _) (y _)), φ.map_sup (y _) (y _), φ.map_inf x (K.pow (h.mem _)), φ.map_pow (h.mem _), h.eq]

theorem commute {u' : Label L U} {v'} (k : Sends φ u' v') (c : v.Commute v') : u.Commute u' := fun V => (h.inv_iff (k.mem V)).1 (k.eq V ▸ c V)

theorem lawOn {V} (x : K V) : v.lawOn (φ V) = u.lawOn V := by simp only [Label.lawOn, ← h.eq, ← φ.map_inf (h.mem _) x, φ.rk_eq (K.inf (h.mem _) x)]

end Sends
end GaussianFoundations.Points.Isotropic
