import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.KoszulCycles
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.KoszulResolution

noncomputable section
namespace RamanujanBound.Variety.Map
open Function CategoryTheory Excess Variety.Mod
variable {k : Type} [Field k] {X V : Variety k} (f : Map V X) (J : Ideal X.A) [X.Homog J] {m c : ℕ}

def fromIdeal : f.pull (X.O.sub J) ⟶ V.O := f.pullMap (X.O.incl J) ≫ f.pullStructureSheafIso.hom

@[simp] theorem fromIdeal_toPull (a : J) : (f.fromIdeal J).hom (f.toPull _ a) = f.ring a := f.pullStructureSheafIso_toPull a

theorem range_fromIdeal : (f.fromIdeal J).hom.range = J.map f.ring := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.2 fun a ha => ⟨_, f.fromIdeal_toPull J ⟨a, ha⟩⟩)
  rintro _ ⟨x, rfl⟩
  exact (f.univ_toPull _).mem _ (fun a => f.fromIdeal_toPull J a ▸ Ideal.mem_map_of_mem _ a.2) x

theorem fromIdeal_comm (a b) : f.fromIdeal J a • b = f.fromIdeal J b • a := by
  let s := (f.fromIdeal J).hom.smulRight (LinearMap.id (R := V.A) (M := f.Pull J))
  have : s = s.flip := Pull.ext f fun a => Pull.ext f fun b => by
    simpa [s, f.fromIdeal_toPull J a, f.fromIdeal_toPull J b] using congrArg (f.toPull J) (show a.1 • b = b.1 • a from Subtype.ext (mul_comm a.1 b.1))
  exact congr($this a b)

variable {J} [IsNoetherianRing X.A] [IsNoetherianRing V.A]

theorem like_tor_wedge (hX : X.IsLocalCompleteIntersectionOf J m) (hV : V.IsLocalCompleteIntersectionOf (J.map f.ring) c) (n : ℕ) :
    Like .univ (((ker (f.fromIdeal J)).wedge n).modIdeal (J.map f.ring)) (f.tor (X.O.quot J) n) := by
  obtain ⟨P, e, flat, sur, first, ex, res⟩ := (X.O.quot J).exists_flat_chain
  obtain ⟨N, d, p, hp⟩ := (X.O.sub J).exists_finite_free
  have range {F : X.Mod} (q : F ⟶ X.O.sub J) : (q ≫ X.O.incl J).hom.range ≤ J := by rintro _ ⟨x, rfl⟩; exact (q x).2
  obtain ⟨u, hu⟩ := exists_chainHom (K := wedgeChain (p ≫ X.O.incl J)) (wedgeChain_zero _ (range p)) sur first ex
  have nat (x) : (f.pullMap p ≫ f.fromIdeal J) (f.toPull _ x) = f.ring ((p ≫ X.O.incl J) x) := f.fromIdeal_toPull J (p x)
  obtain ⟨a, ha⟩ := exists_pullHom u f nat
  obtain ⟨γ, hγ⟩ := exists_induces (a := a) (f.pullLin_surjective hp) (fun n r z hr hz => by
    obtain ⟨r, rfl⟩ := (f.pullLin_exact (u := (p ≫ X.O.incl J).hom.ker.subtype) (fun x => by simp) hp r).1 hr
    exact exists_boundary u f nat ex ha r hz) n
  have le : J.map f.ring • ⊤ ≤ γ.hom.ker := Submodule.smul_le.2 fun b hb x _ => by
    obtain ⟨b, rfl⟩ := (f.range_fromIdeal J).ge hb
    exact (map_smul ..).trans (hγ.smul_eq_zero (f.pullLin_surjective hp) b x)
  have like := (res .univ).like_tor (T := f.rightExact) (U := .univ) (Set.mapsTo_univ ..) (fun n => RightExact.acyclic_of_flat (flat n)) n
  refine (Like.of_isoOn (desc γ _ le) fun y _ => ?_).trans like.symm
  suffices V.IsoOn {y} (desc γ _ le).hom from this y rfl
  by_cases hy : y ∈ V.zeros (J.map f.ring)
  swap
  · refine .mk (injOn_iff_disjoint.2 ?_) (surjOn_iff_disjoint.2 ?_) <;> refine Set.disjoint_singleton_left.2 fun h => hy ?_
    · exact (supp_modIdeal_subset (supp_sub _ h)).2
    · exact f.le_pt.1 (supp_quot_ring.le (f.rightExact.supp_tor _ n (like.supp.ge ⟨trivial, supp_quot _ h⟩).2))
  obtain ⟨l, hl, rfl⟩ := hX _ (f.le_pt.2 hy)
  obtain ⟨j, hj⟩ := free_lift ((X.O.sub J).freeDesc (fun i => -(l.get i).deg) (fun i => ⟨_, hl.mem _ (l.get_mem i)⟩)
    fun i => X.O.mem_of_eq (l.get i).mem (neg_neg _).symm) p fun _ => hp _
  have gen (b) (hb : b ∈ J) : ∃ t ∉ (f.pt y).ideal, t * b ∈ (j ≫ p ≫ X.O.incl J).hom.range := by
    refine (hl.span b hb).imp fun t h => ⟨h.1, Ideal.span_le.2 (fun s hs => ?_) h.2⟩
    obtain ⟨_, h, rfl⟩ := List.mem_map.1 hs
    obtain ⟨i, rfl⟩ := List.get_of_mem h
    exact ⟨.single i 1, by rw [reassoc_of% hj]; simp⟩
  have s : X.SurjOn {f.pt y} (j ≫ p).hom := surjOn_iff.2 <| by
    rintro _ rfl b
    obtain ⟨t, ht, x, e⟩ := gen b b.2
    exact ⟨t, ht, x, Subtype.ext e⟩
  replace s : V.SurjOn {y} (f.pullMap j ≫ f.pullMap p).hom := by
    have := (s.pull f).mono (T := {y}) (by simp)
    rwa [Mod.hom_comp, pullLin_comp] at this
  have q : Quasi (pre (f.pullMap j) a) y := by
    refine (Quasi.of_resolves (u := pre j u) (BundleOfRank.resolves (by simpa using bundleOfRank_free (X := X) (Fin l.length)) _ hX (range (j ≫ p))
      (by rintro _ rfl; exact gen)) first ex fun x => ?_).pull f (f.pullWedge _) _ (fun n x => ?_) fun n x => ?_
    · exact (hu _).trans (congrArg J.mkQ (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality j.hom) x))
    · rw [f.pullWedge_toPull, f.pullWedge_toPull]
      exact down_powerSemilinearMap _ (fun x => nat (j x)) x
    · rw [f.pullWedge_toPull]
      exact (congrArg (a.app n).hom (map_powerSemilinearMap _ (f.toPull _) j.hom (f.pullLin j.hom) (fun _ => rfl) x)).trans (ha ..)
  have r : Reg y.ideal (f.fromIdeal J).hom.range c := f.range_fromIdeal J ▸ hV.reg hy
  refine .mk (injOn_iff.2 ?_) (surjOn_iff.2 ?_)
  · rintro _ rfl ⟨x⟩ hx
    obtain ⟨b, hb, e⟩ := (hγ.pre _).inj q r (f.fromIdeal_comm J) s hx
    exact ⟨b, hb, (Submodule.Quotient.mk_eq_zero _).2 (f.range_fromIdeal J ▸ e)⟩
  · rintro y rfl x
    obtain ⟨b, hb, z, e⟩ := (hγ.pre _).surj q (r.of_le (LinearMap.range_comp_le_range (f.pullMap j ≫ f.pullMap p).hom _) <| by
      rintro _ ⟨z, rfl⟩
      obtain ⟨b, hb, w, e⟩ := surjOn_iff.1 s y rfl z
      exact ⟨b, hb, w, (congrArg (f.fromIdeal J).hom e).trans (map_smul ..)⟩) x
    exact ⟨b, hb, Submodule.Quotient.mk z, e⟩

end RamanujanBound.Variety.Map
