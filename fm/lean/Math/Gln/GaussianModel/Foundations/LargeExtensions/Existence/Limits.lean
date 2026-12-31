import Gln.GaussianModel.Foundations.LargeExtensions.Existence.RichSets

noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub Filter Topology
variable {L : Lin} [World L] {I : Type} {𝒰 : Ultrafilter I} {m : I → Extension L} {m' : Extension L}
  (Λ : EquivariantLimit 𝒰 (fun i => (m i).N) (fun _ => 1) m'.N)

def limDiv (D : ∀ i, (m i).N.Div) : m'.N.Div := Classical.epsilon fun E => ∀ i, Λ.term i E = D i

theorem term_limDiv {D : ∀ i, (m i).N.Div} {C} (h : ∀ᶠ i in 𝒰, ddeg |D i| ≤ C) : ∀ i, Λ.term i (limDiv Λ D) = D i :=
  Classical.epsilon_spec (Λ.exists_div D (C := C) (by simpa using h))

theorem same_of_eventually {D E} (h : ∀ᶠ i in 𝒰, Same (Λ.term i D) (Λ.term i E)) : Same D E :=
  eq_of_eventually (Λ.tendsto_divisorDegree _) (by simpa [Same] using h)

theorem keeps_lim [Λ.Diagonal] (term_base : ∀ D i, Λ.term i (m'.base.div D) = (m i).base.div D)
    (to_base : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Λ.To (fun i => (m i).base X) (m'.base X))
    {m₀ : Extension L} {t : Set (El m₀)} {g : ∀ i, El m₀ → El (m i)} (r : Rich t) (k : ∀ᶠ i in 𝒰, Keeps t (g i)) :
    Keeps t fun a => (⟨fun n => Λ.lim fun i => (g i a).sub n, limDiv Λ fun i => (g i a).div⟩ : El m') := by
  intro _ q x hx h
  have T j n : Λ.To (fun i => (g i (x j)).sub n) (Λ.lim fun i => (g i (x j)).sub n) := by
    obtain ⟨S, c, o⟩ := Sited.exists_fixed ((x j).sub n)
    refine to_lim Λ c (k.mono fun i k => (on_iff c).2 fun p h => k.two (hx j) (hx j) (.perm n p) (o p h)) fun ε p => ?_
    obtain ⟨b, hb, z, d⟩ := r.exists_bdl_sub_dist_le (hx j) n p
    refine ⟨ht (b.sub n), k.mono fun i k => ?_⟩
    obtain ⟨z, l⟩ := k.one hb (.ht n _) ⟨z, le_rfl⟩
    exact ⟨_, z, Eq.trans_le (k.two hb (hx j) (.dist n _) rfl) d, by simpa using l⟩
  have D j := term_limDiv Λ (D := fun i => (g i (x j)).div) (k.mono fun i k => k.one (hx j) (.size (ddeg |(x j).div|)) le_rfl)
  replace h := k.mono fun i k => k q x hx h
  cases q with
  | inf n => exact (((T 0 n).inf (T 1 n)).congr h).unique (T 2 n)
  | map f => exact (((T 0 _).map f).congr h).unique (T 1 _)
  | comap f => exact (((T 0 _).comap f).congr h).unique (T 1 _)
  | perm n p => exact ((Λ.to_perm p (T 0 n)).congr h).unique (T 1 n)
  | base X => exact ((T 0 _).congr h).unique (to_base _ X)
  | rk n r => exact eq_of_eventually (T 0 n).tendsto_rk h
  | dist n r => exact eq_of_eventually ((T 0 n).tendsto_dist (T 1 n)) h
  | ht n r => exact (T 0 n).ht_le (by simp only [div_one]; exact h)
  | vol n r => exact eq_of_eventually ((T 0 n).tendsto_vol _) (by simp only [div_one, D]; exact h)
  | bound n => exact bound_lim Λ (T 0 n) (T 1 n) (by simp only [D]; exact h)
  | size r => exact le_of_tendsto (Λ.tendsto_divisorDegree _) (by simp only [div_one, Limit.term_abs, D]; exact h)
  | div E => exact same_of_eventually Λ (by simp only [D, term_base]; exact h)
  | add r => exact same_of_eventually Λ (by simp only [map_add, map_smul, D]; exact h)
  | sup => exact same_of_eventually Λ (by simp only [Λ.term_sup, D]; exact h)

theorem exists_generic_above (s : (Neutral : Class L).HasSwaps) : ∃ (m : Extension L) (A : Set (El m)), Generic A := by
  have : Nonempty (Extension L) := ⟨.self s⟩
  refine Generic.exists _ fun I 𝒰 _ m => ?_
  obtain ⟨m', Λ, _, d, t⟩ := Extension.exists_limit 𝒰 m
  exact ⟨m', fun x => ⟨fun n => Λ.lim fun i => (x i).sub n, limDiv Λ fun i => (x i).div⟩, fun _ _ _ => keeps_lim Λ d t⟩

end GaussianFoundations.Large
