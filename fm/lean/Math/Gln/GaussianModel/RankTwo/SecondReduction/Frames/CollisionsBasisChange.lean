import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Torsion

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K L : Lin} [Tensor K] [ValuedField K] {α κ κ' : Type} [Finite κ] [Finite κ'] {𝒜 : Ordinary Q R K}
  {x : Row α 𝒜} {A : α → K.Sub Unit} {C : K.Sub Unit} {D : α →₀ ℝ} {φ : K.Map Unit Unit}

theorem len_preimage (f : K.Map κ κ') {M Y : K.Mod κ} (v : M ≲ Y) (J) : len M (Y ⊔ sub (f.preimage J)) = len (f.act M) (f.act Y ⊔ sub J) := by
  have l (M) : f.act M ≤ sub f.range := by rw [← act_sub, Lax.map_top]; gcongr; exact le_top
  have := len_act_act f M (Y ⊔ sub (f.preimage J))
  rwa [sup_assoc, sup_of_le_left (sub.mono (f.preimage_mono bot_le)), act_sup, act_sub, f.image_preimage, inf_comm, Hom.map_inf, ← sup_inf_assoc_of_le _ (l Y),
    len_inf_of_le (l M), eq_comm] at this

variable [PolyClosed R] [Q.Linear]

theorem relations_preimage (o : (On 𝒜.sitesᶜ).HasMap φ) (z : 0 ≤ D) : x.relations κ (fun k => φ.preimage (A k)) D = (diagonal κ φ).preimage (x.relations κ A D) := by
  ext y
  simp only [Lin.Map.mem_preimage, x.mem_relations, Lin.Sub.mem_pow]
  refine forall₂_congr fun k _ => forall_congr' fun i => ?_
  have := 𝒜.oper_mem_right (κ := κ) (κ' := κ) (x := fun p => Sum.elim (fun _ => y p.1) (φ fun _ => y p.1) p.2) (x.isMonic_root k (z k)).rem (𝒜.stable o)
    (Lin.Sub.mem_pi.2 fun j => (Lin.Map.rel_graph (f := φ) (x := fun _ => y j)).2 rfl)
  have : φ.graph.Rel (fun _ => 𝒜.rem κ (x.root k (D k)) y i) fun _ => 𝒜.rem κ (x.root k (D k)) (diagonal κ φ y) i := by
    convert Lin.Sub.mem_pi.1 this i using 0
    rw [Lin.Sub.Rel]; congr! 1; ext (_ | _) <;> simp [Acts.rem, diagonal_apply]
  rw [Lin.Map.rel_graph.1 this]

theorem Scaled.relations_sup (t : Scaled x) (o : ∀ k, On 𝒜.sitesᶜ (A k)) (c : On 𝒜.sitesᶜ C) (z : 0 ≤ D) (l : mass D ≤ Nat.card κ) :
    x.relations κ (A · ⊔ C) D = x.relations κ A D ⊔ C.pow κ := by
  have e : t.natural κ (A · ⊔ C) D = t.natural κ A D ⊔ C.pow κ := by
    simp only [natural, Lin.Sub.pow_sup, ← sup_assoc]
    refine le_antisymm (fun y h => ?_) (Finset.le_inf fun _ m => sup_le_sup_right (Finset.inf_le m) _)
    choose! u hu v hv e using fun k m => Lin.Sub.mem_sup.1 (Lin.Sub.mem_finsetInf.1 h k m)
    obtain ⟨w, -, r, m⟩ := 𝒜.exists_rem_eq (s := D.support) (fun k _ => IsMonic.root (Q := Q) (t.int k) (z k))
      (fun i _ j _ ne => .root (t.int i) (t.int j) (t.distinct ne)) l v
    refine Lin.Sub.mem_sup.2 ⟨y - w, Lin.Sub.mem_finsetInf.2 fun k i => ?_, w, m C (𝒜.stable c) hv, by simp⟩
    rw [← e k i, add_sub_assoc]
    exact add_mem (hu k i) (le_sup_left (a := t.zeros κ D k) (by simp [r k i]))
  have b : Function.Bijective (t.dilate κ) := ⟨(Lin.Map.injective_iff _).2 t.ker_dilate, fun y => by simpa using t.range_dilate.ge (x := y) trivial⟩
  rw [t.relations_eq (fun k => Class.sup _ (o k) c) z, t.relations_eq o z, e, ← Lin.Map.image_inv _ _ b, Lin.Map.image_sup, Lin.Map.image_inv, Lin.Map.image_inv,
    Anchored.preimage_pow ⟨_, t.on_dilate, c⟩, t.ker_dilate, bot_sup_eq]

end RankTwoForms.Integers.Frames
