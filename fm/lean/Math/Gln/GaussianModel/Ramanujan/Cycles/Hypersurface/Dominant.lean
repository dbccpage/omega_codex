import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Universal

noncomputable section
namespace RamanujanBound.Hyper
open Variety MvPolynomial
open Function hiding eval
variable {k : Type} [CommRing k] {Y V : Variety k} {ν ν' κ τ σ J : Type} {f : Map V Y}

def Free (f : Map V Y) (b : ν → J) (u : ν → V.A) : Prop :=
  ∀ (g : Y.G) (d : J →₀ ℕ) (G : MvPolynomial ν Y.A), (∀ m, G.coeff m ∈ Y.deg g) → G.IsWeightedHomogeneous (fun v => Finsupp.single (b v) 1) d →
    G.eval₂ f.ring u ∈ V.torsion V.A → ∀ m, G.coeff m ∈ Y.torsion Y.A

theorem Free.comp {b : ν → J} {u : ν → V.A} {b' : ν' → J} {u' : ν' → V.A} (h : Free f b u) (e : ν' → ν) (i : Injective e)
    (eq : ∀ v, b (e v) = b' v ∧ u (e v) = u' v) : Free f b' u' := fun g d G deg hom t m => by
  rw [← coeff_rename_mapDomain e i]
  refine h g d _ (fun m => ?_) (fun m z => ?_) (by simpa [eval₂_rename, comp_def, eq]) _
  · by_cases n : (rename e G).coeff m = 0
    · simp [n]
    obtain ⟨m, rfl, -⟩ := coeff_rename_ne_zero _ _ _ n
    simp [coeff_rename_mapDomain e i, deg]
  obtain ⟨m, rfl, n⟩ := coeff_rename_ne_zero _ _ _ z
  simpa only [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj i, eq] using hom n

private theorem coeff_sum {R : Type} [CommRing R] (G : MvPolynomial (κ ⊕ ν) R) (a b) :
    ((sumRingEquiv R κ ν G).coeff a).coeff b = G.coeff (a.sumElim b) := by
  simp [sumRingEquiv, AddMonoidAlgebra.curryRingEquiv, AddMonoidAlgebra.curryAddEquiv]

private theorem mem_of_torsion (y : V.Point) {a : V.A} (t : a ∈ V.torsion V.A) : a ∈ y.ideal :=
  let ⟨_, n, e⟩ := mem_torsion_iff_forms.1 t y
  (y.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left n

theorem Free.hyper [V.Integral] [Fintype σ] [Fintype τ] [Fintype κ] [Nontrivial σ] {b : ν ⊕ τ → J} {u : ν → V.A} {L : τ → V.A}
    (h : Free f b (Sum.elim u L)) (S : V.System σ) (e : κ ⊕ τ ≃ σ) (zero : ∑ i, S.val (e (.inr i)) * L i = 0) {i : τ}
    (n : S.val (e (.inr i)) ∉ V.generic.ideal) (b' : κ → J) : Free (f.comp S.hyperMap) (Sum.elim b' b)
      (Sum.elim (fun j => S.dual.val (e (.inl j))) (Sum.elim (fun v => S.hyperMap.ring (u v)) fun j => S.dual.val (e (.inr j)))) := by
  classical
  intro g d G deg hom t m
  let φ := algebraMap V.A V.generic.ideal.ResidueField
  have ker a : φ a = 0 ↔ a ∈ V.generic.ideal := Ideal.algebraMap_residueField_eq_zero
  clear_value φ
  let ψ := eval₂Hom (C.comp (φ.comp f.ring)) (Sum.elim (fun v => C (φ (u v))) (X (σ := τ)))
  have key a (z : eval (fun i => φ (L i)) (ψ ((sumRingEquiv _ _ _ G).coeff a)) = 0) :=
    h g (d - a.weight fun v => Finsupp.single (b' v) 1) ((sumRingEquiv _ _ _ G).coeff a) (by simp [coeff_sum, deg])
      (fun m n => by simp only [← hom (coeff_sum G a m ▸ n), Finsupp.weight_apply, Finsupp.sum_sumElim]; exact (add_tsub_cancel_left ..).symm) <|
      V.generic_ideal.le <| (ker _).1 <| (RingHom.congr_fun (f := φ.comp (eval₂Hom f.ring (Sum.elim u L))) (g := (eval fun i => φ (L i)).comp ψ)
        (ringHom_ext (by simp [ψ]) (by simp [ψ])) _).trans z
  obtain ⟨s, hs, n'⟩ := V.generic.exists_form
  obtain ⟨η, H⟩ := S.exists_point φ (Ne.isUnit (mt (ker _).1 n)) hs (mt (ker _).1 n')
  let lift := eval₂Hom (C.comp f.ring) (Sum.elim (fun j => X (e (.inl j))) (Sum.elim (fun v => C (u v)) fun j => X (e (.inr j))))
  replace H := H (lift G) <| mem_of_torsion η <| by
    convert t
    refine RingHom.congr_fun (f := S.toHyper.comp lift) (g := eval₂Hom _ _) (ringHom_ext (fun a => ?_) ?_) G
    · simp only [lift, RingHom.comp_apply, eval₂Hom_C, S.toHyper_C]; rfl
    · rintro (_ | _ | _) <;> simp only [lift, RingHom.comp_apply, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, S.toHyper_C, S.toHyper_X]
  let θ := ((sumRingEquiv V.generic.ideal.ResidueField κ τ).toRingHom.comp (rename e.symm).toRingHom)
  replace H : θ (map φ (linear S.val)) ∣ map ψ (sumRingEquiv _ _ _ G) := (map_dvd θ H).trans <| Eq.dvd <|
    RingHom.congr_fun (f := θ.comp ((map φ).comp lift)) (g := (map ψ).comp (sumRingEquiv _ _ _).toRingHom)
      (ringHom_ext (by simp [θ, lift, ψ]) (by simp [θ, lift, ψ])) G
  have const : constantCoeff (θ (map φ (linear S.val))) = linear fun j => φ (S.val (e (.inr j))) := by simp [linear, ← e.sum_comp, θ]
  by_contra bad
  obtain ⟨a, n, dvd⟩ := exists_coeff_dvd H (fun z => bad <| by
    rw [← Finsupp.comapDomain_sumElim_comapDomain m, ← coeff_sum]
    exact key _ (by rw [← coeff_map, z]; simp) _) fun z => n <| by
      simpa [linear, Pi.single_apply, ker] using congr(eval (Pi.single i 1) $(const.symm.trans z))
  replace dvd := map_dvd (eval fun i => φ (L i)) (const ▸ dvd)
  rw [show eval (fun i => φ (L i)) (linear fun j => φ (S.val (e (.inr j)))) = 0 by simpa [linear] using congr(φ $zero), zero_dvd_iff] at dvd
  refine n (Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left ?_ _)
  exact C_eq_zero.2 ((ker _).2 (core_le (X := Y) (mem_of_torsion (f.pt V.generic) (key a dvd m))))

theorem _root_.RamanujanBound.Variety.Params.Dominant.hyper [V.Integral] [Fintype κ] {B : V.Params} {L : V.System (Option Unit)}
    (h : (B.sum (.single L)).Dominant f) (S : V.System (Option (κ ⊕ Option Unit))) (zero : ∑ i, S.val (some (.inr i)) * L.val i = 0) {i}
    (n : S.val (some (.inr i)) ∉ V.generic.ideal) : ((B.comap S.hyperMap).sum (.single S.dual)).Dominant (f.comp S.hyperMap) := by
  have a : Free f (Sum.map (Sum.elim id B.block) fun _ => ()) (Sum.elim (Sum.elim B.lead B.eqn) L.val) :=
    Free.comp h (Sum.elim (Sum.map .inl .inl) fun | none => .inl (.inr ()) | some _ => .inr (.inr ()))
      (by rintro ((_ | _) | _ | _) ((_ | _) | _ | _) <;> simp) (by rintro ((_ | _) | _ | _) <;> exact ⟨rfl, rfl⟩)
  let e : Option κ ⊕ Option Unit ≃ Option (κ ⊕ Option Unit) := ⟨Sum.elim (Option.map .inl) fun i => some (.inr i),
    fun | none => .inl none | some i => i.map some id, by rintro ((_ | _) | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩
  exact (a.hyper S e zero n fun _ => .inr ()).comp (ν' := (B.ι ⊕ Unit) ⊕ B.τ ⊕ κ ⊕ Option Unit)
    (Sum.elim (Sum.elim (fun j => .inr (.inl (.inl j))) fun _ => .inl none) (Sum.elim (fun v => .inr (.inl (.inr v))) (Sum.map some .inr)))
    (by rintro ((_ | _) | _ | _ | _) ((_ | _) | _ | _ | _) <;> simp) (by rintro ((_ | _) | _ | _ | _) <;> exact ⟨rfl, rfl⟩)

end RamanujanBound.Hyper
