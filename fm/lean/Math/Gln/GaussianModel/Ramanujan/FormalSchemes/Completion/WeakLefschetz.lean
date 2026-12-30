import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.WeakLefschetz
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Depth
import Gln.GaussianModel.Ramanujan.Variety.Koszul.Duality.Main
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition
import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences

namespace RamanujanBound.Formal.Example

open Variety CategoryTheory

variable {k : Type} [Field k] {X : Variety k} {g h : X.G} {r D : ℕ}

theorem deep_cut {M N : X.Mod} (f : M ⟶ N) {u : X.Form} {e : ℕ} (le : r ≤ e) (hu : u.deg = e • h) (d : M.Deep (D + 2) h (g - r • h))
    (inj : X.InjOn .univ (LinearMap.lsmul X.A M u.val)) (ex : Function.Exact (LinearMap.lsmul X.A M u.val) f.hom) (surj : Function.Surjective f.hom) :
    N.Deep (D + 1) h (g - r • h) ∧ ∀ c ∈ (N.H 0).deg g, ∃ b ∈ (M.H 0).deg g, X.mapH 0 f.hom b = c := by
  let m : M.twist (-u.deg) ⟶ M := ⟨LinearMap.lsmul X.A M u.val, fun h => M.smul_mem' u.mem h⟩
  have E : X.ShortExact m.hom f.hom := .of_on inj (fun _ _ => LocalizedModule.map_exact _ _ _ ex) fun _ _ => LocalizedModule.map_surjective _ _ surj
  have t : (M.twist (-u.deg)).Deep (D + 2) h g := Mod.deep_twist.2 (by simpa [hu, sub_eq_add_neg] using d.mono le)
  exact ⟨Mod.deep₃ E (t.sub r) (d.of_le (by omega)), fun c hc => E.exists₃ hc ((t 1 (by omega) 0).le (by simpa using E.δ_mem hc))⟩

variable [X.Projective] [X.Integral]

theorem exists_lift (smooth : X.RegularAlong ⊥) (hh : X.Ample h) (d : X.O.Deep X.dim h (g - r • h)) (l : List X.Form)
    (deg : ∀ u ∈ l, ∃ e > r, u.deg = e • h) (len : D + 1 + l.length = X.dim) (dim : ∀ x : X.Point, (∀ u ∈ l, u.val ∈ x.ideal) → x.dim ≤ D + 1)
    (J : Ideal X.A) [X.Homog J] (e : J = .ofList (l.map Form.val)) : (X.O.modIdeal J).Deep (D + 1) h (g - r • h) ∧
      ∀ c ∈ ((X.O.modIdeal J).H 0).deg g, ∃ b ∈ (X.O.H 0).deg g, X.mapH 0 (Submodule.mkQ _) b = c := by
  induction l generalizing D J with
  | nil =>
    have b : Function.Bijective (X.O.toQuot (J • ⊤)).hom := ⟨LinearMap.ker_eq_bot.1 (by simp [e]), Submodule.mkQ_surjective _⟩
    have iso : X.IsoOn .univ (X.O.toQuot (J • ⊤)).hom := fun _ _ => ⟨LocalizedModule.map_injective _ _ b.1, LocalizedModule.map_surjective _ _ b.2⟩
    exact ⟨(Mod.deep_congr _ iso).1 (d.of_le len.le),
      fun c hc => Mod.exists_preimage (Mod.mapH (X.O.toQuot (J • ⊤)) 0) hc ((Mod.mapH_bijective iso 0).2 c)⟩
  | cons u l ih =>
    obtain ⟨⟨n, lt, hu⟩, deg⟩ := List.forall_mem_cons.1 deg
    rw [List.length_cons] at len
    let K : Ideal X.A := .ofList (l.map Form.val)
    have : X.Homog K := X.homog_span (List.forall_mem_map.2 fun u _ => ⟨_, u.mem⟩)
    obtain ⟨d, lift⟩ := ih (D := D + 1) deg (by omega) (fun x z => by
      by_contra! c
      obtain ⟨y, le, m, b⟩ := x.exists_zero_of_ample (fun _ : Unit => u) (fun _ => hu ▸ hh.nsmul (by omega)) (by simp; omega)
      have := dim y (List.forall_mem_cons.2 ⟨m (), fun u m => le (z u m)⟩)
      simp at b; omega) K rfl
    have reg := (smooth.mono (by simp)).regularSeq_of_dim (l := l ++ [u]) fun x z => by
      have := dim x fun v m => z (Ideal.subset_span (List.mem_map_of_mem (by simpa [or_comm] using m)))
      simp; omega
    rw [List.map_append] at reg
    replace e : J = .span {u.val} ⊔ K := e.trans (Ideal.ofList_cons ..)
    have le : (K • ⊤ : Submodule X.A X.A) ≤ J • ⊤ := Submodule.smul_mono_left (le_sup_right.trans e.ge)
    obtain ⟨d, step⟩ := deep_cut (M := X.O.modIdeal K) (N := X.O.modIdeal J) ⟨Submodule.factor le, by rintro _ _ ⟨a, h, rfl⟩; exact ⟨a, h, rfl⟩⟩ lt.le hu d
      (regularSeq_singleton.1 reg.of_append) (by
        refine (Submodule.Quotient.mk_surjective _).forall.2 fun a => (Submodule.Quotient.mk_eq_zero _).trans
          (.trans ?_ (Submodule.Quotient.mk_surjective _).exists.symm)
        refine .trans ?_ (exists_congr fun b => (eq_comm.trans (Submodule.Quotient.eq _ (x := a) (y := u.val * b))).symm)
        simp only [smul_eq_mul, Ideal.mul_top, e, Ideal.mem_span_singleton_sup, ← eq_sub_iff_add_eq']
        simp [mul_comm]) (Submodule.factor_surjective le)
    refine ⟨d, fun c hc => ?_⟩
    obtain ⟨b, hb, rfl⟩ := step c hc
    obtain ⟨a, ha, rfl⟩ := lift b hb
    exact ⟨a, ha, by rw [mapH_mapH]; exact congrArg (X.mapH 0 · a) (LinearMap.ext fun _ => rfl)⟩

theorem exists_section (smooth : X.RegularAlong ⊥) (hh : X.Ample h) {c : ℕ} {t : Fin c → X.Form} (deg : ∀ j, ∃ e > 0, (t j).deg = e • h)
    (len : D + 1 + c = X.dim) (dim : ∀ x : X.Point, (∀ j, (t j).val ∈ x.ideal) → x.dim ≤ D + 1) {I : Ideal X.A} [X.Homog I]
    (mem : I = .span (.range fun j => (t j).val)) {F : X.formal X.A I} (hF : F ∈ X.O.formalDeg I g) : ∃ b ∈ (X.O.H 0).deg g, ∀ N, X.mapH 0 (Submodule.mkQ _) b = F.1 N := by
  obtain ⟨r, d⟩ := (Coherent.of_finite (M := X.O)).exists_deep (D := X.dim) hh (fun x _ max =>
    have := smooth x (by simp)
    deepAt_O (by simp [IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal x.Ring, x.height_eq, Point.dim_eq_zero.2 max])) g
  have lift (N : ℕ) : ∃ b : (X.O.H 0).deg g, X.mapH 0 (Submodule.mkQ _) b.1 = F.1 N := by
    let l := List.ofFn fun j => t j ^ (N + r + 1)
    let J : Ideal X.A := .ofList (l.map Form.val)
    have : X.Homog J := X.homog_span (List.forall_mem_map.2 fun u _ => ⟨_, u.mem⟩)
    have le : J ≤ I ^ N := Ideal.span_le.2 <| List.forall_mem_map.2 <| List.forall_mem_ofFn_iff.2 fun j =>
      Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (mem.ge (Ideal.subset_span ⟨j, rfl⟩)) (N + r + 1))
    obtain ⟨M, ge⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := J) (mem.le.trans <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j =>
      ⟨N + r + 1, Ideal.subset_span (by simp [l])⟩) I.fg_of_isNoetherianRing
    replace ge := Submodule.smul_mono_left (N := (⊤ : Submodule X.A X.A)) ((Ideal.pow_le_pow_right (Nat.le_add_right M N)).trans ge)
    let q : X.O.modIdeal (I ^ (M + N)) ⟶ X.O.modIdeal J := ⟨Submodule.factor ge, by rintro _ _ ⟨a, h, rfl⟩; exact ⟨a, h, rfl⟩⟩
    obtain ⟨b, hb, e⟩ := (exists_lift (D := D) smooth hh d l (List.forall_mem_ofFn_iff.2 fun j => (deg j).elim fun e h =>
      ⟨(N + r + 1) * e, by nlinarith [h.1], by simp [h.2, mul_smul]⟩) (by simpa [l])
      (fun x z => dim x fun j => x.isPrime.mem_of_pow_mem _ (List.forall_mem_ofFn_iff.1 z j)) J rfl).2 _ ((Mod.mapH q 0).map_mem (hF (M + N)))
    have e := congrArg (X.mapH 0 (Submodule.factor (Submodule.smul_mono_left (N := (⊤ : Submodule X.A X.A)) le))) e
    rw [Mod.mapH_hom, mapH_mapH, mapH_mapH] at e
    exact ⟨⟨b, hb⟩, e.trans (.trans (by congr 2; ext; rfl) (F.2 N (M + N) (by omega)))⟩
  have comp {M N : ℕ} (l : M ≤ N) (b : X.H 0 X.A) :
    X.mapH 0 (Submodule.factorPow I X.A l) (X.mapH 0 (Submodule.mkQ _) b) = X.mapH 0 (Submodule.mkQ _) b := mapH_mapH ..
  let q (N : ℕ) := (X.mapH 0 (I ^ N • ⊤ : Submodule X.A X.A).mkQ).restrictScalars k ∘ₗ (X.O.cohomologyDegreePart 0 g).subtype
  have : Module.Finite k (X.O.cohomologyDegreePart 0 g) := Coherent.finite_H (M := X.O) .of_finite 0 g
  obtain ⟨M, stable⟩ := IsArtinian.monotone_stabilizes (R := k) (M := X.O.cohomologyDegreePart 0 g) ⟨fun N => .toDual (q N).ker, fun M N l b (z : q N b = 0) =>
    (comp l b).symm.trans ((congrArg (X.mapH 0 _) z).trans (map_zero _))⟩
  obtain ⟨b, e⟩ := lift M
  refine ⟨b, b.2, fun N => ?_⟩
  obtain ⟨a, e'⟩ := lift (M + N)
  have down {L : ℕ} (l : L ≤ M + N) : q L a = F.1 L := by rw [← F.2 _ _ l, ← e', comp]; rfl
  have : q (M + N) b = q (M + N) a := LinearMap.sub_mem_ker_iff.1 <| (show (q M).ker = (q (M + N)).ker from stable _ (by omega)).le <|
    LinearMap.sub_mem_ker_iff.2 (e.trans (down (by omega)).symm)
  rw [← F.2 N (M + N) (by omega), ← this.trans e']
  exact (comp ..).symm

theorem weakLefschetz_of_ample (smooth : X.RegularAlong ⊥) (hh : X.Ample h) {c : ℕ} {t : Fin c → X.Form} (deg : ∀ j, ∃ e > 0, (t j).deg = e • h)
    (len : D + 1 + c = X.dim) (dim : ∀ x : X.Point, (∀ j, (t j).val ∈ x.ideal) → x.dim ≤ D + 1) {I : Ideal X.A} [X.Homog I]
    (e : I = .span (.range fun j => (t j).val)) : X.WeakLefschetz₃ I := by
  refine ⟨?_, fun g x _ => ?_⟩
  · obtain ⟨y, -, m, -⟩ := X.generic.exists_zero_of_ample t (fun j => (deg j).elim fun _ h => h.2 ▸ hh.nsmul h.1.ne') (by simp; omega)
    exact ⟨y, e.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 m))⟩
  obtain ⟨s, irr, n⟩ := x.exists_form
  obtain ⟨T, span⟩ : (X.O.cohomologyDegreePart 0 g).FG := Module.Finite.iff_fg.1 (Coherent.finite_H (M := X.O) .of_finite 0 g)
  choose m a ha using fun b : X.H 0 X.A => exists_toH_eq_pow_smul (Ideal.le_radical irr) b
  refine ⟨s ^ T.sup m, mt (x.isPrime.mem_of_pow_mem _) n, fun F hF => ?_⟩
  obtain ⟨b, hb, z⟩ := exists_section smooth hh deg len dim e hF
  obtain ⟨a, ha⟩ := (Submodule.span_le (p := ((X.toH X.A).range.comap (LinearMap.lsmul X.A _ (s.val ^ T.sup m))).restrictScalars k)).2
    (fun b h => ⟨s.val ^ (T.sup m - m b) • a b, by rw [map_smul, ha, smul_smul, pow_sub_mul_pow _ (T.le_sup h)]; rfl⟩) (span.ge hb)
  refine ⟨a, smul_eq_toFormal.2 fun N => ?_⟩
  rw [Approx, ← z, ← map_smul]
  exact (congrArg _ ha.symm).trans (mapH_toH ..)

end RamanujanBound.Formal.Example
