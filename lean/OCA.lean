import OCA.Main

namespace OCA

/-- Theorem 1.2. Every condition of the forcing forces both OCA and the strict
continuum inequality. The conjunction is a single sentence of set theory. -/
theorem main_forcing (p : PO) :
    sys.Forces Fin.elim0 p (Sent.OCA.conj Sent.contGtAleph2) :=
  ⟨forces_OCA p, forces_contGtAleph2 p⟩

end OCA
