import Gln.GaussianModel.Ramanujan.Variety.Koszul.RightResolution
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Vanishing

namespace RamanujanBound.Variety.Mod
open CategoryTheory Function

variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {g : X.G} {j : ℕ}

structure GoodFrom (M : X.Mod) (j : ℕ) (g : X.G) : Prop where
  inj : j = 0 → ∀ m ∈ M.deg g, X.toH M m = 0 → m = 0
  surj : j ≤ 1 → ∀ c ∈ (M.H 0).deg g, ∃ m, X.toH M m = c
  higher (i) : j ≤ i + 2 → (M.H (i + 1)).deg g = ⊥

theorem Good.from (h : M.Good g) : M.GoodFrom j g := ⟨fun _ => h.toCohomology_injective_of_good, fun _ => h.toCohomology_surjective_of_good, fun i _ => h.higher i⟩

theorem GoodFrom.good (h : M.GoodFrom 0 g) : M.Good g :=
  .of (fun m hm t => h.inj rfl m hm (toH_eq_zero.2 t)) (h.surj zero_le_one) fun i => h.higher i (Nat.zero_le _)

variable (X) in
theorem exists_goodFrom : ∃ j, ∀ (M : X.Mod) g, M.GoodFrom j g :=
  have ⟨r, h⟩ := X.exists_H_eq_zero
  ⟨r + 2, fun M _ => ⟨nofun, by omega, fun _ _ => (Submodule.eq_bot_iff _).2 fun c _ => h M _ (by omega) c⟩⟩

theorem GoodFrom.coker {f : M ⟶ N} {f' : N ⟶ P} (hM : M.GoodFrom (j + 1) g) (hN : N.Good g) (hf : X.InjOn .univ f.hom)
    (ex : Function.Exact f.hom f'.hom) (hf' : Surjective f'.hom) : P.GoodFrom j g := by
  have E := ShortExact.of_on hf (.of_exact ex) (.of_surjective hf')
  refine ⟨fun _ p hp z => ?_, fun _ c hc => ?_, fun i _ => E.bot₃ (hN.higher i) (hM.higher _ (by omega))⟩
  · obtain ⟨n, hn, rfl⟩ := exists_preimage f' hp (hf' p)
    obtain ⟨c, hc, e⟩ := E.exists₂ (N.toH.map_mem hn) ((mapH_toH ..).trans z)
    obtain ⟨m, hm, rfl⟩ := exists_preimage M.toH hc (hM.surj (by omega) c hc)
    exact (ex n).2 ⟨m, hN.bijOn.injOn (f.map_mem hm) hn ((mapH_toH ..).symm.trans e)⟩
  · obtain ⟨b, hb, rfl⟩ := E.exists₃ hc ((hM.higher 0 (by omega)).le (E.δ_mem hc))
    obtain ⟨n, -, rfl⟩ := hN.exists hb
    exact ⟨_, (mapH_toH ..).symm⟩

end RamanujanBound.Variety.Mod
