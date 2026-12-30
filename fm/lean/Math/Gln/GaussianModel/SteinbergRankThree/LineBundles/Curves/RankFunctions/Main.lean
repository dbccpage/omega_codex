import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.StateFunctor
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter Topology NefGradedModule Function
universe u
variable {M M' : Weights} {R : Type u} [Ring R] [Length R] {e e' : ℕ} {P Q N T : NefGradedModule M R} {C C' : Coefficients} {a b : M.nef} {δ ε : M.Vert}

@[irreducible] def Factor.next (F : Factor M C) (ρ : State M R e) : State M R (2 * e) := Realise.pull ρ.model (F.exists_state _).choose

theorem State.le_rk_add (ρ : State M R e) {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} {s} (h : IsResolution d s) :
    ρ.rk ((K 1).scalar (M.pow_mem h.mem e)) ≤ ρ.rk (d 1) + ρ.rk (d 0) :=
  have g := h.good
  (ρ.le_of_eq (g _) (g _) ((g _).prod (g _)) ((g _).prod (g _)) (inr _ _) (fst _ _) (by ext; simp)).trans (ρ.kills h)

theorem State.shortExact (ρ : State M R e) (p : P.Good) (q : Q.Good) (n : N.Good) {u : P ⟶ Q} {v : Q ⟶ N} (i : ∀ a, Injective (u.app a))
    (x : ∀ a, Function.Exact (u.app a) (v.app a)) (s : ∀ a, Surjective (v.app a)) :
    ρ.rk u = ρ.size P ∧ ρ.rk v = ρ.size N ∧ ρ.size Q = ρ.size P + ρ.size N := by
  have g := p.prod (q.prod n)
  have z (a) := (x a).apply_apply_eq_zero
  have h := ρ.le_rk_add <| .const g (d := fst _ _ ≫ u ≫ inl _ _ ≫ inr _ _ + (snd _ _ ≫ fst _ _) ≫ v ≫ inr _ _ ≫ inr _ _) (by ext <;> simp [z])
    fun a => lenMod_of_le fun ⟨y, w, t⟩ m => by
      obtain ⟨rfl, w, rfl⟩ : y = 0 ∧ ∃ t, u.app a t = w := by simpa [map_eq_zero_iff _ (i a), x a w] using m
      obtain ⟨t, rfl⟩ := s a t
      exact ⟨(w, t, 0), by simp⟩
  rw [show scalar (P.prod (Q.prod N)) _ = 𝟙 _ by ext <;> simp] at h
  grw [ρ.add_le g g, ρ.le_of_eq g g p q (v := u) _ _ rfl, ρ.le_of_eq g g q n (v := v) _ _ rfl] at h
  have k : ρ.rk (𝟙 (P.prod (Q.prod N))) = _ := ρ.size_sum p (q.prod n) (isSum ..) g
  have l := ρ.size_sum q n (isSum ..) (q.prod n)
  refine ⟨?_, ?_, ?_⟩ <;> linarith [ρ.le_source p q u, ρ.le_target q n v, ρ.add_le_size p q n (u := u) (v := v) (hom_ext z)]

theorem Factor.pairs (F : Factor M C) (ρ : State M R e) (p : P.Good) {U j} (m : MeasurableSet U) (l : U ⊆ C.colour ⁻¹' {j}) (s : P.Supported (F.bump U)) :
    F.Pairs U (fun a => ρ.size (P.shift a)) ((F.next ρ).size P) := by
  convert (F.exists_state ρ.model.R).choose_spec _ (Realise.good _ p) U j m l (Realise.supported _ s) using 1
  · exact funext fun a => (Realise.hilbert_eq _ p a).symm
  · unfold next; exact congrArg (Rank.rk _) ((Realise.push ρ.model.Φ).map_id P)

theorem State.exists_good (ρ : State M R e) (p : P.Good) :
    ∃ (R' : Type (u + 1)) (_ : Ring R') (_ : Length R') (P' : NefGradedModule M R'), P'.Good ∧ ∀ a, P'.hilbert a = ρ.size (P.shift a) :=
  ⟨_, _, _, _, Realise.good ρ.model p, Realise.hilbert_eq _ p⟩

end SteinbergRankThree.Bundles.Curves
