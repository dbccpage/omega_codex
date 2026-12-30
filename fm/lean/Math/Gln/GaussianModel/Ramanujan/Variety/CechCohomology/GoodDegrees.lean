import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DirectSums

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {f : M ⟶ N} {g : N ⟶ P} {d e : X.G} {ι : Type} {L : ι → X.Mod}

theorem Good.eq_zero (h : M.Good d) {m : M} (hm : m ∈ M.deg d) (t : m ∈ X.torsion M) : m = 0 :=
  h.bijOn.injOn hm (zero_mem _) (by rwa [map_zero, toH_eq_zero])

theorem Good.exists (h : M.Good d) {c : X.H 0 M} (hc : c ∈ (M.H 0).deg d) : ∃ m ∈ M.deg d, X.toH M m = c := h.bijOn.surjOn hc

theorem Good.of (inj : ∀ m ∈ M.deg d, m ∈ X.torsion M → m = 0) (surj : ∀ c ∈ (M.H 0).deg d, ∃ m, X.toH M m = c)
    (higher : ∀ i, (M.H (i + 1)).deg d = ⊥) : M.Good d :=
  ⟨⟨fun _ => M.toH.map_mem, fun m hm n hn e => sub_eq_zero.1 (inj _ (sub_mem hm hn) (toH_eq_zero.1 (by simp [e]))),
    fun c hc => exists_preimage M.toH hc (surj c hc)⟩, higher⟩

theorem good_iff : M.Good d ↔ Set.BijOn (X.toH M) (M.deg d) (M.cohomologyDegreePart 0 d) ∧ ∀ i, M.cohomologyDegreePart (i + 1) d = ⊥ := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem good_twist : (M.twist e).Good d ↔ M.Good (d + e) := by
  simp only [good_iff, cohomologyDegreePart_twist]

theorem Good.retract (h : N.Good d) (f : M ⟶ N) (r : N ⟶ M) (e : ∀ m, r (f m) = m) : M.Good d := by
  have E (i c) : X.mapH i r.hom (X.mapH i f.hom c) = c := by simp [mapH_mapH, show r.hom ∘ₗ f.hom = .id from LinearMap.ext e]
  refine .of (fun m hm t => by rw [← e m, h.eq_zero (f.map_mem hm) (map_mem_torsion _ t), map_zero]) (fun c hc => ?_)
    fun i => eq_bot_of_injective (mapH f _) (LeftInverse.injective (E _)) (h.higher i)
  obtain ⟨n, -, hn : _ = X.mapH 0 f.hom c⟩ := h.exists ((mapH f 0).map_mem hc)
  exact ⟨r n, by rw [← mapH_toH, hn, E]⟩

theorem good_congr (f : M ⟶ N) (h : Bijective f.hom) : M.Good d ↔ N.Good d :=
  let e := isoOfBijective f h
  ⟨(·.retract e.inv e.hom (hom_inv_apply e)), (·.retract e.hom e.inv (inv_hom_apply e))⟩

theorem good_of_null (h : X.Null M) : M.Good d ↔ M.deg d = ⊥ :=
  ⟨fun g => eq_bot_iff.2 fun m hm => g.eq_zero hm (h m),
    fun e => .of (fun _ hm _ => e.le hm) (fun c _ => ⟨0, by simp [h.H_eq_zero c]⟩) fun _ => eq_bot_iff.2 fun c _ => h.H_eq_zero c⟩

theorem good_of_chart {a : X.A} (ha : a ∈ X.irr.radical) (h : Bijective fun m : M => a • m) : M.Good d :=
  .of (fun _ _ => eq_zero_of_chart ha h) (fun c _ => (toH_bijective_of_chart ha h).2 c) fun _ => eq_bot_iff.2 fun c _ => H_eq_zero_of_chart ha h c

theorem Good.δ_eq_zero (hP : P.Good d) (E : X.ShortExact f.hom g.hom) (hg : Surjective g.hom) {i : ℕ} {c : X.H i P} (hc : c ∈ (P.H i).deg d) :
    E.δ i c = 0 := by
  cases i with
  | succ i => rw [show c = 0 from (hP.higher i).le hc, map_zero]
  | zero =>
    obtain ⟨p, -, rfl⟩ := hP.exists hc
    obtain ⟨n, rfl⟩ := hg p
    exact (E.exact₃ 0).apply_apply_eq_zero (X.toH N n)

theorem good_H : (M.H 0).Good d ↔ ∀ i, (M.H (i + 1)).deg d = ⊥ :=
  ⟨fun h i => eq_bot_of_injective (mapH M.toH _) (X.mapH_toH_bijective M _).1 (h.higher i),
    fun h => .of (fun _ _ t => (X.torsion_H M).le t) (fun c _ => (X.toH_H_bijective M).2 c)
      fun i => eq_bot_of_surjective (mapH M.toH _) (X.mapH_toH_bijective M _).2 (h i)⟩

theorem Good.exact' (E : X.ShortExact f.hom g.hom) (hM : M.Good d) (hN : N.Good d) {n : N} (hn : n ∈ N.deg d) (z : g n ∈ X.torsion P) :
    ∃ m ∈ M.deg d, f m = n := by
  obtain ⟨b, hb, e⟩ := E.exists₂ (c := X.toH N n) (N.toH.map_mem hn) (toH_eq_zero.2 z)
  obtain ⟨m, hm, rfl⟩ := hM.exists hb
  exact ⟨m, hm, hN.bijOn.injOn (f.map_mem hm) hn e⟩

theorem good₂ (hf : Injective f.hom) (h : Function.Exact f.hom g.hom) (hg : Surjective g.hom) (hM : M.Good d) (hP : P.Good d) : N.Good d := by
  have E := ShortExact.of_exact hf h hg
  refine .of (fun n hn t => ?_) (fun c hc => ?_) fun i => E.bot₂ (hM.higher i) (hP.higher i)
  · obtain ⟨m, hm, rfl⟩ := exists_preimage f hn ((h n).1 (hP.eq_zero (g.map_mem hn) (map_mem_torsion _ t)))
    rw [hM.eq_zero hm ((map_mem_torsion_iff hf).1 t), map_zero]
  · obtain ⟨p, hp, e : _ = X.mapH 0 g.hom c⟩ := hP.exists ((mapH g 0).map_mem hc)
    obtain ⟨n, hn, rfl⟩ := exists_preimage g hp (hg p)
    obtain ⟨b, hb, e⟩ := E.exists₂ (c := c - X.toH N n) (sub_mem hc (N.toH.map_mem hn)) (by simp [e])
    obtain ⟨m, -, rfl⟩ := hM.exists hb
    exact ⟨f m + n, by rw [map_add, ← mapH_toH, e, sub_add_cancel]⟩

theorem good₁ (hf : Injective f.hom) (h : Function.Exact f.hom g.hom) (hg : Surjective g.hom) (hN : N.Good d) (hP : P.Good d) : M.Good d := by
  have E := ShortExact.of_exact hf h hg
  refine .of (fun m hm t => (map_eq_zero_iff _ hf).1 (hN.eq_zero (f.map_mem hm) (map_mem_torsion _ t))) (fun c hc => ?_)
    fun i => eq_bot_iff.2 fun c hc => ?_
  · obtain ⟨n, hn, e : _ = X.mapH 0 f.hom c⟩ := hN.exists ((mapH f 0).map_mem hc)
    obtain ⟨m, rfl⟩ := (h n).1 (hP.eq_zero (g.map_mem hn) (toH_eq_zero.1 (by rw [← mapH_toH, e, (E.exact₂ 0).apply_apply_eq_zero])))
    exact ⟨m, E.injective e⟩
  · obtain ⟨b, hb, rfl⟩ := E.exists₁ hc ((hN.higher i).le ((mapH f _).map_mem hc))
    exact hP.δ_eq_zero E hg hb

theorem Good.exact (E : X.ShortExact f.hom g.hom) (hM : M.Good d) (hN : N.Good d) {n : N} (hn : n ∈ N.deg d) (z : g n = 0) :
    ∃ m ∈ M.deg d, f m = n := hM.exact' E hN hn (z ▸ zero_mem _)

theorem good₃ (hf : Injective f.hom) (h : Function.Exact f.hom g.hom) (hg : Surjective g.hom) (hM : M.Good d) (hN : N.Good d) : P.Good d := by
  have E := ShortExact.of_exact hf h hg
  refine .of (fun p hp t => ?_) (fun c hc => ?_) fun i => E.bot₃ (hN.higher i) (hM.higher _)
  · obtain ⟨n, hn, rfl⟩ := exists_preimage g hp (hg p)
    obtain ⟨m, -, rfl⟩ := hM.exact' E hN hn t
    exact h.apply_apply_eq_zero m
  · obtain ⟨b, hb, rfl⟩ := E.exists₃ hc ((hM.higher 0).le (E.δ_mem hc))
    obtain ⟨n, -, rfl⟩ := hN.exists hb
    exact ⟨g n, rfl⟩

theorem Good.surjOn (E : X.ShortExact f.hom g.hom) (hM : (M.H 1).deg d = ⊥) (hN : N.Good d) (hP : P.Good d) :
    Set.SurjOn g.hom (N.deg d) (P.deg d) := fun p hp => by
  obtain ⟨b, hb, e⟩ := E.exists₃ (P.toH.map_mem hp) (hM.le (E.δ_mem (P.toH.map_mem hp)))
  obtain ⟨n, hn, rfl⟩ := hN.exists hb
  exact ⟨n, hn, hP.bijOn.injOn (g.map_mem hn) hp e⟩

theorem _root_.RamanujanBound.Variety.IsSum.good {u : ∀ j, L j ⟶ M} {p : ∀ j, M ⟶ L j} (h : X.IsSum (fun j => (u j).hom) fun j => (p j).hom) :
    M.Good d ↔ ∀ j, (L j).Good d := by
  refine ⟨fun g j => g.retract (u j) (p j) (h.retract j), fun g => .of (fun m hm t => ?_) (fun c hc => ?_) fun i => h.H_eq_bot.2 fun j => (g j).higher i⟩
  · have z (j) : p j m = 0 := (g j).eq_zero ((p j).map_mem hm) (map_mem_torsion _ t)
    simpa [z, eq_comm] using (h.sum m).exists
  · choose m _ e using fun j => (g j).exists ((mapH (p j) 0).map_mem hc)
    obtain ⟨t, ht⟩ := ((h.H 0).sum c).exists
    exact ⟨∑ j ∈ t, u j (m j), by simpa only [map_sum, ← mapH_toH, e, mapH_hom] using ht⟩

theorem good_prod : (M.prod N).Good d ↔ M.Good d ∧ N.Good d :=
  ⟨fun h => ⟨h.retract (inl M N) (fst M N) fun _ => rfl, h.retract (inr M N) (snd M N) fun _ => rfl⟩,
    fun h => good₂ (f := inl M N) (g := snd M N) LinearMap.inl_injective .inl_snd LinearMap.snd_surjective h.1 h.2⟩

theorem good_pi [Finite ι] : (pi L).Good d ↔ ∀ j, (L j).Good d := by
  classical exact (X.isSum_pi fun j => L j).good (u := piIncl L) (p := piProj L)

theorem good_sum : (sum L).Good d ↔ ∀ j, (L j).Good d := by
  classical exact (X.isSum_sum fun j => L j).good (u := sumIncl L) (p := sumProj L)

theorem good_free {e : ι → X.G} : (X.free e).Good d ↔ ∀ j, X.O.Good (d + e j) := by
  obtain ⟨u, p, h⟩ := exists_isSum_free X e
  exact h.good.trans (forall_congr' fun _ => good_twist)

end RamanujanBound.Variety.Mod
